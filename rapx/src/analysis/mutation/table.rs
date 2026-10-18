//! Hand-written summaries for std interior-mutability types, write
//! primitives, and index accessors (spec §"手工表"). Table entries take
//! precedence over MIR analysis.

use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;

use crate::analysis::alias::adt_from_ty;
use crate::helpers::name::get_cleaned_def_path_name;

/// A template place: start from parameter `base` (0-indexed) or the return
/// place (`ret`), optionally deref once, then optionally descend the
/// transparent-wrapper `value` chain.
///
/// `value_chain` targets the *wrapped value* (`T`), not a fixed field index:
/// from the current ADT it repeatedly follows the `value` field through
/// `Cell` / `RefCell` / `UnsafeCell` until the type is no longer a wrapper.
/// This keeps the target on the innermost `T` regardless of the wrappers'
/// internal field layout (e.g. `RefCell`'s `value` is field 1, not 0).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct PlaceTemplate {
    pub base: usize,
    pub ret: bool,
    pub deref: bool,
    pub value_chain: bool,
}

/// Value relation template attached to a write or to the return place.
#[derive(Clone, Debug)]
pub(crate) enum ValueTemplate {
    /// The value of parameter `k` (0-indexed) as-is.
    Arg(usize),
    /// `*arg_k` — the pointee of parameter `k`.
    Pointee(usize),
    /// The transparently wrapped value of `arg_k` (e.g. `(*arg_k).value`).
    WrappedValue(usize),
    /// A pointer to the transparently wrapped value of `arg_k`.
    AddrOfWrappedValue(usize),
    /// Dependency set built from template places.
    Depend(Vec<PlaceTemplate>),
}

/// Hand-written summary template for one known function.
#[derive(Clone, Debug, Default)]
pub(crate) struct TableEntry {
    pub writes: Vec<PlaceTemplate>,
    pub ret_derives: Vec<PlaceTemplate>,
    pub values: Vec<(PlaceTemplate, ValueTemplate)>,
}

const fn t(base: usize, deref: bool, value_chain: bool) -> PlaceTemplate {
    PlaceTemplate {
        base,
        ret: false,
        deref,
        value_chain,
    }
}

const fn tr(deref: bool, value_chain: bool) -> PlaceTemplate {
    PlaceTemplate {
        base: 0,
        ret: true,
        deref,
        value_chain,
    }
}

/// (*arg0) —— 整体 pointee（容器粒度）
const W_POINTEE0: &[PlaceTemplate] = &[t(0, true, false)];
/// (*arg0) 后沿透明包装的 value 链落到内部 T
const W_VALUE0: &[PlaceTemplate] = &[t(0, true, true)];
const R_POINTEE0: &[PlaceTemplate] = &[t(0, true, false)];
const R_VALUE0: &[PlaceTemplate] = &[t(0, true, true)];
/// 两个 pointee 参数（swap 族）：(*arg0) 与 (*arg1)
const W_POINTEE01: &[PlaceTemplate] = &[t(0, true, false), t(1, true, false)];
/// 两个参数的值链（Cell/RefCell::swap）
const W_VALUE01: &[PlaceTemplate] = &[t(0, true, true), t(1, true, true)];
/// 仅第二个 pointee 参数（copy 族）：(*arg1)
const W_POINTEE1: &[PlaceTemplate] = &[t(1, true, false)];

fn entry_v(
    writes: &'static [PlaceTemplate],
    ret_derives: &'static [PlaceTemplate],
    values: Vec<(PlaceTemplate, ValueTemplate)>,
) -> TableEntry {
    TableEntry {
        writes: writes.to_vec(),
        ret_derives: ret_derives.to_vec(),
        values,
    }
}

/// cleaned path 的候选归一化（impl 段/类型段随 rustc 版本形态不一）：
///   c1: 原样；c2: 去掉以 '<'/'{'/'[' 开头的段；c3: c2 再去掉类型段（首字母大写）。
fn path_candidates(path: &str) -> Vec<String> {
    let c1 = path.to_string();
    let segs: Vec<&str> = path.split("::").collect();
    let c2: Vec<&str> = segs
        .iter()
        .copied()
        .filter(|s| !s.starts_with('<') && !s.starts_with('{') && !s.starts_with('['))
        .collect();
    let c3: Vec<&str> = c2
        .iter()
        .copied()
        .filter(|s| !s.chars().next().is_some_and(char::is_uppercase))
        .collect();
    let mut out = vec![c1, c2.join("::"), c3.join("::")];
    out.dedup();
    out
}

/// 精确条目（键为 module::name 形式）。
/// 注：`core::cell::get` 会同时命中 UnsafeCell::get 与 Cell::get（c3 归一化
/// 抹掉类型段），两者的语义不同，故不在此处理，见 `lookup` 的按 self 类型区分。
fn exact_entry(path: &str) -> Option<TableEntry> {
    Some(match path {
        // 内部可变性写：`set` 只写入；`replace` 还返回旧值。
        // `replace` 另在 alloc 路径下出现（cleaned path 的归一化变体）。
        "core::cell::set" => entry_v(
            W_VALUE0,
            &[],
            vec![(t(0, true, true), ValueTemplate::Arg(1))],
        ),
        "core::cell::replace" | "alloc::cell::replace" => entry_v(
            W_VALUE0,
            &[],
            vec![
                (t(0, true, true), ValueTemplate::Arg(1)),
                (tr(false, false), ValueTemplate::WrappedValue(0)),
            ],
        ),
        // Cell::swap 与 RefCell::swap 模板相同：两个 cell 的值互换
        "core::cell::swap" => entry_v(
            W_VALUE01,
            &[],
            vec![
                (t(0, true, true), ValueTemplate::WrappedValue(1)),
                (t(1, true, true), ValueTemplate::WrappedValue(0)),
            ],
        ),
        // 内部可变性访问器（返回指向被包裹值 T 的指针）
        "core::cell::as_ptr" => entry_v(
            &[],
            R_VALUE0, // Cell::as_ptr
            vec![(tr(false, false), ValueTemplate::AddrOfWrappedValue(0))],
        ),
        "core::cell::get_mut" => entry_v(
            &[],
            R_VALUE0, // Cell::get_mut / RefCell::get_mut
            vec![(tr(false, false), ValueTemplate::AddrOfWrappedValue(0))],
        ),
        // guard 结构体仅知指向容器（索引/内部布局未知）
        "core::cell::borrow" | "core::cell::borrow_mut" => entry_v(
            &[],
            R_VALUE0,
            vec![(
                tr(false, false),
                ValueTemplate::Depend(vec![t(0, true, false)]),
            )],
        ),
        // Rc/Arc: 引用指向 Rc 堆内容，地址不是 `&(*arg0)`；get_mut 还返回 Option
        "alloc::rc::make_mut" | "alloc::rc::get_mut" => entry_v(
            &[],
            R_POINTEE0,
            vec![(
                tr(false, false),
                ValueTemplate::Depend(vec![t(0, true, false)]),
            )],
        ),
        "alloc::sync::make_mut" | "alloc::sync::get_mut" => entry_v(
            &[],
            R_POINTEE0,
            vec![(
                tr(false, false),
                ValueTemplate::Depend(vec![t(0, true, false)]),
            )],
        ),
        // 裸写/交换原语
        "core::ptr::write" | "core::ptr::mut_ptr::write" => entry_v(
            W_POINTEE0,
            &[],
            vec![(t(0, true, false), ValueTemplate::Arg(1))],
        ),
        "core::ptr::write_volatile" | "core::ptr::mut_ptr::write_volatile" => entry_v(
            W_POINTEE0,
            &[],
            vec![(t(0, true, false), ValueTemplate::Arg(1))],
        ),
        "core::ptr::swap" | "core::ptr::mut_ptr::swap" | "core::mem::swap" => entry_v(
            W_POINTEE01,
            &[],
            vec![
                (t(0, true, false), ValueTemplate::Pointee(1)),
                (t(1, true, false), ValueTemplate::Pointee(0)),
            ],
        ),
        "core::ptr::copy" | "core::ptr::copy_nonoverlapping" => entry_v(
            W_POINTEE1,
            &[],
            vec![(
                t(1, true, false),
                ValueTemplate::Depend(vec![t(0, true, false), t(1, true, false)]),
            )],
        ),
        "core::mem::replace" => entry_v(
            W_POINTEE0,
            &[],
            vec![
                (t(0, true, false), ValueTemplate::Arg(1)),
                (tr(false, false), ValueTemplate::Pointee(0)),
            ],
        ),
        // 裸 slice 构造：返回引用的地址来自数据指针，长度也影响 slice 元数据；
        // pointee 是数据指针指向的内存。
        "core::slice::from_raw_parts"
        | "core::slice::raw::from_raw_parts"
        | "core::slice::from_raw_parts_mut"
        | "core::slice::raw::from_raw_parts_mut" => entry_v(
            &[],
            R_POINTEE0,
            vec![(
                tr(false, false),
                ValueTemplate::Depend(vec![t(0, false, false), t(1, false, false)]),
            )],
        ),
        // 索引访问器（配合截断近似）：返回指向 *arg0（切片/容器）元素的指针。
        // `[T]::get_mut`/`get_unchecked_mut`/`first_mut`/`last_mut` 的 impl 段在
        // cleaned path 里被 c2/c3 归一化抹掉；`Vec::get_unchecked_mut` 同理。
        // 返回 `Option`，且索引未知：只知指向容器。
        "core::slice::get_mut"
        | "core::slice::get_unchecked_mut"
        | "core::slice::first_mut"
        | "core::slice::last_mut"
        | "alloc::vec::get_unchecked_mut" => entry_v(
            &[],
            R_POINTEE0,
            vec![(
                tr(false, false),
                ValueTemplate::Depend(vec![t(0, true, false)]),
            )],
        ),
        // 原子操作（C2(b)）：Atomic*::{store, swap, fetch_*, compare_exchange*}。
        // c3 归一化抹掉类型段，所有 Atomic* 类型折叠为同一键（与
        // core::cell::* 行同理）。free fn `atomic_store`/`atomic_swap`
        // （core 私有原语）同模板。
        // store 写入参数值；swap/fetch/compare_exchange 保守地依赖自身内存
        // （返回旧值，且 compare_exchange 可能不写）。
        "core::sync::atomic::store" | "core::sync::atomic::atomic_store" => entry_v(
            W_POINTEE0,
            &[],
            vec![(t(0, true, false), ValueTemplate::Arg(1))],
        ),
        "core::sync::atomic::swap"
        | "core::sync::atomic::fetch_add"
        | "core::sync::atomic::fetch_sub"
        | "core::sync::atomic::fetch_and"
        | "core::sync::atomic::fetch_or"
        | "core::sync::atomic::fetch_xor"
        | "core::sync::atomic::compare_exchange"
        | "core::sync::atomic::compare_exchange_weak"
        | "core::sync::atomic::atomic_swap" => entry_v(
            W_POINTEE0,
            &[],
            vec![(
                t(0, true, false),
                // The stored value depends on the argument (swap/fetch value,
                // compare_exchange's current value) as well as on the previous
                // memory contents.
                ValueTemplate::Depend(vec![t(0, true, false), t(1, false, false)]),
            )],
        ),
        _ => return None,
    })
}

/// Look up a callee in the table. None = analyze its MIR instead.
pub(crate) fn lookup(tcx: TyCtxt<'_>, def_id: DefId) -> Option<TableEntry> {
    let path = get_cleaned_def_path_name(tcx, def_id);
    for cand in path_candidates(&path) {
        // `core::cell::get` 归一化后同时命中 `UnsafeCell::get`（返回 `*mut T`，
        // 指向被包裹值，有指针语义）与 `Cell::get`（`T: Copy` 时按值返回 copy，
        // 无可别名目标）。仅前者有表条目：按 impl 自身类型区分；`Cell::get`
        // 落到 MIR（纯读，不产生 writes），避免把 copy 的写入误判为 self.cell。
        if cand == "core::cell::get" {
            if impl_self_is(tcx, def_id, "core::cell::UnsafeCell") {
                return Some(entry_v(
                    &[],
                    R_VALUE0,
                    vec![(tr(false, false), ValueTemplate::AddrOfWrappedValue(0))],
                ));
            }
            continue;
        }
        if let Some(e) = exact_entry(&cand) {
            return Some(e);
        }
    }
    trait_fallback(tcx, def_id)
}

/// `def_id` 是否为定义在 `self_path`（如 `core::cell::UnsafeCell`）的 impl
/// 上的关联项。用于按键冲突时按接收者类型消歧。
fn impl_self_is(tcx: TyCtxt<'_>, def_id: DefId, self_path: &str) -> bool {
    let Some(item) = tcx.opt_associated_item(def_id) else {
        return false;
    };
    let Some(impl_did) = item.impl_container(tcx) else {
        return false; // trait 方法 / 无 impl
    };
    let self_ty = tcx.type_of(impl_did).skip_binder();
    match adt_from_ty(self_ty) {
        Some((adt_did, _)) => get_cleaned_def_path_name(tcx, adt_did) == self_path,
        None => false,
    }
}

/// Index/IndexMut/Deref/DerefMut 的 impl 方法：返回值指向 *self（trait 语义
/// 保证），对一切实现统一适用（RefMut/Box/Vec 索引/用户 Deref 类型全覆盖）。
fn trait_fallback(tcx: TyCtxt<'_>, def_id: DefId) -> Option<TableEntry> {
    use rustc_middle::ty::AssocContainer;
    let item = tcx.opt_associated_item(def_id)?;
    // 目标 trait 的 DefId：MIR 可能直接引用 trait 方法的 DefId（container ==
    // Trait），也可能引用 impl 方法的 DefId（container == TraitImpl）。
    // inherent impl（如 `impl S`）无 trait 语义；且在其上调用 `impl_trait_ref`
    // 会触发 `impl_trait_header` 查询并 ICE，故直接排除。
    let trait_did = match item.container {
        AssocContainer::Trait => tcx.parent(def_id),
        AssocContainer::TraitImpl(_) => {
            let impl_did = tcx.parent(def_id);
            tcx.impl_trait_ref(impl_did).skip_binder().def_id
        }
        AssocContainer::InherentImpl => return None,
    };
    let trait_path = get_cleaned_def_path_name(tcx, trait_did);
    if !matches!(
        trait_path.as_str(),
        "core::ops::index::Index"
            | "core::ops::index::IndexMut"
            | "core::ops::deref::Deref"
            | "core::ops::deref::DerefMut"
    ) {
        return None;
    }
    let name = tcx.item_name(def_id);
    if matches!(name.as_str(), "index" | "index_mut" | "deref" | "deref_mut") {
        // 索引未知：只知道返回值指向容器（*arg0）。
        Some(entry_v(
            &[],
            R_POINTEE0,
            vec![(
                tr(false, false),
                ValueTemplate::Depend(vec![t(0, true, false)]),
            )],
        ))
    } else {
        None
    }
}
