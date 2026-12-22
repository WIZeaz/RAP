use super::ContextBuilder;
use crate::analysis::testgen::context::{ApiCall, StmtKind, Var};
use crate::analysis::testgen::contract_score::ContractArg;
use crate::analysis::testgen::mri::{ApiInteraction, ApiKey, CallId, DataRelation, ParamPair};

impl<'tcx> ContextBuilder<'tcx, '_> {
    pub(crate) fn call_at(&self, id: CallId) -> (&ApiCall<'tcx>, Var) {
        let stmt = &self.cx.stmts()[id.0];
        (stmt.as_apicall(), stmt.place())
    }

    /// A call result starts a fresh root, even when its type is a reference.
    pub(crate) fn root_of(&self, var: Var) -> Option<Var> {
        std::iter::successors(Some(var), |v| self.borrow_parent.get(v).copied())
            .last()
            .filter(|v| !v.is_dummy())
    }

    /// Enumerate interactions in program order, independently of writes and contracts.
    /// Equal interactions can have different still-effective writes at each call site.
    pub(crate) fn interactions(
        &self,
        callee: ApiKey<'tcx>,
        args: &[ContractArg],
    ) -> impl Iterator<Item = (CallId, ApiInteraction<'tcx>)> + '_ {
        // Pending borrows preserve roots. Keep original positions when skipping dummy inputs.
        let roots: Vec<_> = args
            .iter()
            .enumerate()
            .filter_map(|(idx, arg)| Some((idx + 1, self.root_of(arg.var)?)))
            .collect();
        self.cx
            .stmts()
            .iter()
            .enumerate()
            .filter_map(move |(idx, stmt)| {
                let StmtKind::Call(call) = stmt.kind() else {
                    return None;
                };
                let relation = self.data_flow(call, stmt.place(), &roots)?;
                let interaction = ApiInteraction {
                    f: ApiKey::new(self.tcx, call.fn_did, call.generic_args),
                    g: callee,
                    relation,
                };
                Some((CallId(idx), interaction))
            })
    }

    fn data_flow(
        &self,
        call: &ApiCall<'tcx>,
        ret: Var,
        roots: &[(usize, Var)],
    ) -> Option<DataRelation> {
        let mut pairs = Vec::new();
        for (i, x) in std::iter::once(ret)
            .chain(call.args.iter().copied())
            .enumerate()
        {
            let Some(root) = self.root_of(x) else {
                continue;
            };
            for &(j, other) in roots {
                if root == other {
                    pairs.push(ParamPair { i, j });
                }
            }
        }
        DataRelation::new(pairs)
    }
}
