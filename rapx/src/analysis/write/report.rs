use glob::Pattern;
use rustc_abi::VariantIdx;
use rustc_hir::def::DefKind;
use rustc_middle::ty::{self, TyCtxt, TypingEnv};
use serde::Serialize;
use std::{fmt::Write as _, path::PathBuf};

use super::{AccessPath, Projection, WriteAnalysis, WriteGaps, types::Frame};
use crate::analysis::{
    Analysis,
    api_dependency::{self, ApiDependencyGraph, is_def_id_public},
};

pub struct WriteAnalyzer<'tcx> {
    tcx: TyCtxt<'tcx>,
    filter: Option<Pattern>,
    dump: Option<PathBuf>,
    mono: bool,
}

impl<'tcx> WriteAnalyzer<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>, glob: Option<&str>, dump: Option<PathBuf>, mono: bool) -> Self {
        let filter =
            glob.map(|g| Pattern::new(g).unwrap_or_else(|e| panic!("invalid glob {g}: {e}")));
        Self {
            tcx,
            filter,
            dump,
            mono,
        }
    }
}

#[derive(Serialize)]
struct Api {
    api: String,
    instance: String,
    writes: Vec<Write>,
    ret_refs: Vec<ReturnRef>,
    gaps: WriteGaps,
}

#[derive(Serialize)]
struct Write {
    path: String,
    place: String,
    argument: usize,
    fields: Vec<usize>,
}

#[derive(Serialize)]
struct ReturnRef {
    slot: String,
    targets: Vec<String>,
    unknown: bool,
}

fn render(frame: Frame<'_>, names: &[String], p: &AccessPath) -> Write {
    let argument = p.local.as_usize();
    let mut place = names
        .get(argument - 1)
        .filter(|name| !name.is_empty())
        .cloned()
        .unwrap_or_else(|| format!("_{argument}"));
    let mut prefix = AccessPath::new(p.local);
    let mut variant = VariantIdx::ZERO;
    for (n, &step) in p.projection.iter().enumerate() {
        match step {
            Projection::Deref => {
                // Field and index syntax auto-dereference their base. Keep
                // every trailing dereference so *p and **p stay distinct.
                if p.projection[n + 1..]
                    .iter()
                    .all(|s| *s == Projection::Deref)
                {
                    place.insert(0, '*');
                }
            }
            Projection::IndexAny => place.push_str("[*]"),
            Projection::Downcast(v) => {
                variant = v;
                if let Some(ty) = frame.path_ty(&prefix)
                    && let ty::Adt(adt, _) = ty.kind()
                    && let Some(def) = adt.variants().get(v)
                {
                    write!(place, "<{}>", def.name).unwrap();
                }
            }
            Projection::Field(i) => {
                let field = frame.path_ty(&prefix).and_then(|t| match t.kind() {
                    ty::Adt(adt, _) => adt
                        .variants()
                        .get(variant)?
                        .fields
                        .get(i)
                        .map(|f| f.name.to_string()),
                    _ => None,
                });
                place.push('.');
                place.push_str(&field.unwrap_or_else(|| i.as_usize().to_string()));
                variant = VariantIdx::ZERO;
            }
        }
        prefix.projection.push(step);
    }
    Write {
        argument,
        place,
        path: p.to_string(),
        fields: p.fields().fields.iter().map(|f| f.as_usize()).collect(),
    }
}

impl Analysis for WriteAnalyzer<'_> {
    fn run(&mut self) {
        let tcx = self.tcx;
        let graph = self.mono.then(|| {
            let mut graph = ApiDependencyGraph::new(tcx);
            graph.build(&api_dependency::Config {
                visit_config: api_dependency::VisitConfig {
                    include_unsafe: true,
                    include_unstable_api: true,
                    ..Default::default()
                },
                ..Default::default()
            });
            graph
        });
        let mut analysis = WriteAnalysis::new(tcx);
        let mut apis = Vec::new();
        for &local in tcx.mir_keys(()) {
            let id = local.to_def_id();
            if !matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn)
                || !is_def_id_public(id, tcx)
            {
                continue;
            }
            let api = tcx.def_path_str(id);
            if (api.ends_with("dummy") && tcx.def_span(id).is_dummy())
                || self.filter.as_ref().is_some_and(|f| !f.matches(&api))
            {
                continue;
            }
            let names = crate::helpers::name::parse_signature(tcx, id).0;
            let instances = match &graph {
                Some(g) => g.mono_args_for(id),
                None => vec![ty::GenericArgs::identity_for_item(tcx, id)],
            };
            for args in instances {
                let summary = analysis.query_writes(id, args);
                let frame = Frame {
                    tcx,
                    body: tcx.optimized_mir(id),
                    args,
                    env: TypingEnv::post_analysis(tcx, id),
                };
                let writes = summary.writes().map(|p| render(frame, &names, p)).collect();
                let mut ret_refs: Vec<_> = summary
                    .ret_refs
                    .iter()
                    .map(|(p, targets)| ReturnRef {
                        slot: p.to_string(),
                        targets: targets.known.iter().map(ToString::to_string).collect(),
                        unknown: targets.unknown,
                    })
                    .collect();
                ret_refs.sort_by(|a, b| a.slot.cmp(&b.slot));
                apis.push(Api {
                    api: api.clone(),
                    instance: tcx.def_path_str_with_args(id, args),
                    writes,
                    ret_refs,
                    gaps: summary.gaps,
                });
            }
        }
        apis.sort_by(|a, b| a.instance.cmp(&b.instance));
        if let Some(path) = &self.dump {
            let json = serde_json::to_string_pretty(&serde_json::json!({"apis":apis})).unwrap();
            std::fs::write(path, json)
                .unwrap_or_else(|e| panic!("cannot write {}: {e}", path.display()));
            rap_info!("Write report dumped to {}", path.display());
            return;
        }
        let mut text = String::from("Write Report:\n");
        for api in apis {
            writeln!(text, "{}", api.instance).unwrap();
            for w in &api.writes {
                writeln!(text, "  writes: {}  ({})", w.place, w.path).unwrap();
            }
            for r in api.ret_refs {
                writeln!(
                    text,
                    "  returns: {} -> {}{}",
                    r.slot,
                    r.targets.join(", "),
                    if r.unknown { " ?" } else { "" }
                )
                .unwrap();
            }
            if api.gaps != WriteGaps::default() {
                let gaps = serde_json::to_value(api.gaps).unwrap();
                let flags: Vec<_> = gaps
                    .as_object()
                    .unwrap()
                    .iter()
                    .filter(|(_, v)| **v == true)
                    .map(|(k, _)| k.as_str())
                    .collect();
                writeln!(text, "  partial: {}", flags.join(", ")).unwrap();
            }
        }
        rap_info!("{text}");
    }
}
