# <img src="https://raw.githubusercontent.com/safer-rust/RAPx/main/logo.png" width="50%">
RAPx (Rust Analysis Platform with Extensions) [![license: MPL 2.0](https://img.shields.io/badge/license-MPL%202.0-brightgreen)](./LICENSE-MPL)[![docs.rs](https://img.shields.io/badge/docs-docs.rs-blue)](https://docs.rs/rapx) is an advanced static analysis platform for Rust. It provides an extensible framework for building and integrating powerful analysis capabilities that go beyond those available in the standard rustc compiler, empowering developers to reason about safety, robustness, and performance at a deeper level.

RAPx is available on crates.io. [![crates.io](https://img.shields.io/badge/crates.io-latest-orange)](https://crates.io/crates/rapx)

## Features
# ![logo](https://raw.githubusercontent.com/safer-rust/RAPx/main/feature.png)
RAPx is structured into two layers: a core layer offering essential program analysis algorithms (e.g., alias and dataflow analysis), and an application layer implementing specific tasks such as bug detection. This separation of concerns promotes modular development and fosters collaboration between algorithm and application developers.

The project is still under heavy development. For further details, please refer to the [RAPx-Book](https://safer-rust.github.io/RAPx-Book/).

## Quick Start

Install the latest `nightly` toolchain, on which rapx is compiled. This just needs to be done once on your machine. If the toolchain exists,
this will do nothing.

```shell
rustup toolchain install nightly --profile minimal --component rustc-dev,rust-src,llvm-tools-preview
cargo +nightly install rapx --git https://github.com/safer-rust/RAPx.git
```

For more configuration information, please check `rapx/src/analysis/testgen/driver.rs`. 

Finally, run `cargo rapx test` on the tested project directory to start LifeSonar. LifeSonar automatically synthesize programs for the tested library, execute them with Miri and report the results.

```shell
cargo +nightly rapx [rapx options] -- [cargo check options]
```

or by setting up default toolchain to the required version.
```shell
rustup default nightly
```

Everything after `--` is forwarded verbatim to `cargo check`, so `--target` and other
cargo flags work for cross-compiled or bare-metal (`#![no_std]`) crates:

```shell
# verify a no_std kernel crate for a bare-metal target
cargo rapx verify --crate ostd -- --target x86_64-unknown-none
```

Here `ostd` is the kernel crate from [asterinas/asterinas](https://github.com/asterinas/asterinas/tree/main/ostd).

Make sure the target is installed first (`rustup target add x86_64-unknown-none`).

Check out supported options with `-help`:

```shell
$ cargo rapx --help

Usage: cargo rapx [OPTIONS] <COMMAND> [-- [CARGO_FLAGS]]

Commands:
  analyze  perform various analyses on the crate, e.g., alias analysis, callgraph generation
  check    check potential vulnerabilities in the crate, e.g., use-after-free, memory leak
  opt      detect code optimization opportunities
  verify   verify annotated functions in the crate, e.g., identify #[rapx::verify] targets
  help     Print this message or the help of the given subcommand(s)

Options:
      --timeout <TIMEOUT>        specify the timeout seconds in running rapx
      --test-crate <TEST_CRATE>  specify the tested package in the workspace
  -h, --help                     Print help
  -V, --version                  Print version

NOTE: multiple detections can be processed in single run by 
appending the options to the arguments. Like `cargo rapx check -f -m`
will perform two kinds of detection in a row.

Examples:

  1. detect use-after-free and memory leak:
     cargo rapx check -f -m
  2. detect optimization opportunities:
     cargo rapx opt
  3. perform alias analysis:
     cargo rapx analyze alias
  4. verify annotated functions:
     cargo rapx verify --prepare-targets
```

### `analyze` command

```
Usage: cargo rapx analyze <COMMAND>

Commands:
  alias       alias analysis (meet-over-paths by default)
  adg         API dependency graphs
  callgraph   callgraph generation
  write       field-sensitive writes through input references
  dataflow    dataflow graphs
  heapowner   analyze heap-owning types
  paths       path-sensitive CFG paths
  range       range analysis
  scan        basic crate info
  mir         print MIR
  dot-mir     print MIR as DOT
  help        Print this message or the help of the given subcommand(s)

Options:
  -h, --help  Print help
```

#### `analyze write`

Run from the crate you want to analyze.

```sh
cargo rapx analyze write
cargo rapx analyze write --glob '*update*' --dump api_writes.json
cargo rapx analyze write --mono
```

The report lists possible writes through input references, including references
inside by-value arguments. It keeps whole-object writes and field writes separate.
For example, assigning to `self.buf[i].x` produces `self.buf[*].x`. The index is
abstracted while the field after it is retained. A borrow alone produces no write.

`--mono` uses the instances selected by API dependency analysis. Each JSON entry
in `apis` includes the API, instance, `writes`, returned reference origins
(`ret_refs`) and boolean coverage flags (`gaps`). Each write records the full
abstract MIR path, a readable place, the one-based argument number and the
zero-based field indices. Check the full path when dereferences or variants matter.

Explicit library models take priority. For other resolved functions, RAPx
analyzes available MIR, including dependency and standard library bodies.
When MIR is unavailable, RAPx records the targets reachable through mutable
references in the signature and sets `gaps.unknown_callee`. This includes
references inside by-value arguments. Shared borrows stop the traversal.
Unresolved indirect calls, raw pointers, interior mutability and cross-function
reference rebinding can still leave gaps. An empty list does not establish purity.

Within RAPx, reuse `analysis::write::WriteAnalysis::new(tcx)` and call
`query_writes(def_id, generic_args)` on demand. Use `summary.may_write(&path)`
to test a specific input path. A write to `s.pair` covers `s.pair.x` and
`s.pair.y` lazily. Coverage stops at each dereference, so assigning a
reference slot alone does not write through it. The JSON `writes` array and
`summary.writes()` list the stored roots. `written_fields()` projects those
roots onto deduplicated field chains. The initial limits are
12 projections per path, 16 targets per reference and 32 levels of call
discovery. Reaching a cutoff sets `gaps.truncated`.

### `check` command

```
Usage: cargo rapx check [OPTIONS]

Options:
  -f, --uaf [<UAF>]    detect use-after-free/double-free (optional level, default 1)
  -m, --mleak          detect memory leakage
  -h, --help           Print help
```

### `opt` command

```
Usage: cargo rapx opt
```

### `verify` command

The `verify` command provides a contract-based verification pipeline for functions annotated with `#[rapx::verify]`. It uses path-sensitive backward/forward analysis and Z3-based SMT solving to prove safety properties.

```
Usage: cargo rapx verify [OPTIONS]

Options:
      --prepare-targets            identify #[rapx::verify] functions and list their safety contracts
      --postfix-repeat <N|auto>  number of extra SCC postfix repetitions during path enumeration; `auto` enables automatic loop-depth detection (default auto)
      --mode <MODE>               verification mode: scan, targeted (default scan)
      --skip-invariant            skip struct invariant checks and derive safety via constructor-mutator-method chains
      --debug-contracts          print expanded contract assertions for debug purposes
      --crate <CRATE>             filter verification targets to a specific crate (Rust crate name or Cargo package name)
      --module <MODULE_PATH>     filter verification targets to a specific module path within the crate
  -h, --help                      Print help
```

Verification modes:
- `scan` — auto-detect: verify all functions with unsafe callees or struct invariants
- `targeted` — only verify functions annotated with `#[rapx::verify]`

Options:
- `--skip-invariant` — works with both modes; skips struct invariant checks and instead derives safety requirements automatically from constructor-mutator-method chains

**Filtering targets:** `--crate` and `--module` work in any mode and can be combined. When analyzing standard-library workspaces or sub-workspaces:

```bash
# Verify a specific module (single crate or workspace)
cargo rapx verify --module my_mod::sub

# Verify a specific crate in a workspace
cargo rapx verify --crate my_crate

# Combine both for precise targeting (e.g. standard library)
cargo rapx verify --crate core --module ptr::NonNull
cargo rapx verify --crate std --module collections::vec
```

When `--module` is used without `--crate`, a `crate_name::module` prefix is also accepted for backward compatibility (e.g. `--module core::ptr` strips the `core::` prefix automatically).

```rust
#![feature(register_tool)]
#![register_tool(rapx)]

#[rapx::verify]
fn init_buffer(buf: *mut u32, len: usize) {
    unsafe {
        // rapx checks: NonNull(buf), Align(buf, u32), InBound(buf, len)
        core::ptr::write(buf.add(len - 1), 0);
    }
}

#[rapx::requires(NonNull(_ptr))]
unsafe fn custom_ptr_op(_ptr: *const i32) -> i32 {
    unsafe { *_ptr }
}
```

Struct fields holding raw pointers can carry `#[rapx::invariant(...)]` annotations. Methods assume the invariants on entry (constructors re-establish them at return), which lets RAPx verify patterns like linked-list `Drop` implementations where the pointer's provenance lives in the type's invariant rather than in the function body:

```rust
// Fields that may be null use the `any(...)` combinator (logical OR;
// commas inside a parenthesised group mean logical AND): every property
// holds whenever the pointer is non-null and vacuously when it is null.
#[rapx::invariant(any(Null(next), (Align(next, Node), ValidPtr(next, Node, 1), Allocated(next, Node, 1), Typed(next, Node), Owning(next))))]
struct Node {
    value: i32,
    prev: *mut Node,
    next: *mut Node,
}

// Option<NonNull<T>> fields express the same conditionality with
// `unwrap_some()`: the property constrains the Some payload only.
#[rapx::invariant(Align(head.unwrap_some(), Node))]
#[rapx::invariant(Allocated(head.unwrap_some(), Node, 1))]
#[rapx::invariant(Typed(head.unwrap_some(), Node))]
#[rapx::invariant(Owning(head.unwrap_some()))]
struct List {
    head: Option<core::ptr::NonNull<Node>>,
}
```

See `tests/verify_cases/linked_list_rawptr` and `tests/verify_cases/linked_list_nonnull` for complete examples proved SOUND end-to-end (including `Box::from_raw` in `Drop`).

Safety properties include: `Align`, `NonNull`, `Allocated`, `InBound`, `Init`, `ValidPtr`, `Deref`, `Ptr2Ref`, and more. See the [RAPx-Book](https://safer-rust.github.io/RAPx-Book/) for the full list.

### Verification Property Support Checklist

This checklist maps RAPx's contract verification to the [Primitive Safety Properties](https://github.com/safer-rust/safety-tags/blob/main/primitive-sp.md) defined in `safer-rust/safety-tags`.

> **Legend**: ✅ = full Z3-based SMT verification (produces SOUND/UNSOUND verdicts)　— = not yet verified (parsed but no SMT lowering)

| safety-tag     | Example                     | Supported |
|----------------|-----------------------------|:---------:|
| `Align`        | Align(p, T)                 |     ✅    |
| `Size`         | Size(T, c)                  |     ✅    |
| `NoPadding`    | !Padding(T)                 |     ✅    |
| `NonNull`      | !Null(p)                    |     ✅    |
| `Allocated`    | Allocated(p, T, len, A)     |     ✅    |
| `InBound`      | InBound(p, T, len)          |     ✅    |
| `NonOverlap`   | !Overlap(dst, src, T, len)  |     ✅    |
| `ValidNum`     | ValidNum(exp, vrange)       |     ✅    |
| `ValidString`  | ValidString(arange)         |     ✅    |
| `ValidCStr`    | ValidCStr(p, len)           |     ✅    |
| `Init`         | Init(p, T, len)             |     ✅    |
| `Unwrap`       | Unwrap(x, T)                |     —     |
| `Typed`        | Typed(p, T)                 |     ✅    |
| `ValidTransmute` \*† | ValidTransmute(T, U)   |     ✅    |
| `SplitTransmute` \*†  | SplitTransmute(T, U)   |     ✅    |
| `Owning`       | Owning(p)                   |     ✅    |
| `Alias`        | Alias(p1, p2)               |     ✅    |
| `Alive`        | Alive(p, l)                 |     ✅    |
| `Pinned`       | Pinned(p, l)                |     —     |
| `NonVolatile`  | !Volatile(p, T, len)        |     —     |
| `Opened`       | Opened(fd)                  |     —     |
| `Trait`        | Trait(T, trait)             |     ✅    |
| `Unreachable`  | !Reachable()                |     —     |
| `ValidPtr` \*  | ValidPtr(p, T, len)         |     ✅    |
| `Deref` \*     | Deref(p, T, len)            |     ✅    |
| `Ptr2Ref` \*   | Ptr2Ref(p, T)               |     ✅    |
| `Layout` \*    | Layout(p, layout)           |     ✅    |

> \* Compound safety properties are composed from primitive SPs: `Deref(p, T, len) = Allocated(p, T, len) && InBound(p, T, len)`, `ValidPtr(p, T, len) = Size(T, 0) || Deref(p, T, len)`, `Ptr2Ref(p, T) = Init(p, T, 1) && Align(p, T) && Alias(p)`, and `Layout(p, l) = Allocated(p)`.
>
> \*† `ValidTransmute` and `SplitTransmute` are specializations of `Typed` for transmute operations: `ValidTransmute(T, U)` checks that a `T`-typed value is a valid bit-pattern of `U`, while `SplitTransmute` checks that every `size_of(U)`-byte contiguous chunk of a `T`-typed value is a valid `U` bit-pattern.

RAPx ships with a curated set of `std` library safety contracts (`std-contracts.json`) that annotate standard library functions with property tags. This enables contract-based verification for common `std`/`core` APIs without requiring user annotations.

Beyond the built-in tags, users can define their own named contracts inside their crate with the `pred!` macro (from `rapx_macros`) — a boolean combination of the primitive safety properties — and reference them from `#[rapx::requires(MyTag(...))]` without rebuilding `rapx`:

```rust
use rapx_macros::pred;

// Name(params) { body } — params carry a role: Ptr | Ty | Expr | Ident.
pred!(Readable(p: Ptr, T: Ty, n: Expr) { NonNull(p) && Align(p, T) && Allocated(p, T, n) && Init(p, T, n) });

#[rapx::requires(Readable(ptr, u8, len))]
unsafe fn read_byte(ptr: *const u8, len: usize) -> u8 { unsafe { *ptr } }
```

The verifier is exercised against real-world safe abstractions built on top of unsafe code — for example `core::slice`-style methods such as `split_at`, `as_chunks`/`as_rchunks`, `as_flattened`, `binary_search`, `partition_dedup`, and `get_disjoint_mut` — where RAPx proves that the internal unsafe operations cannot cause undefined behavior. Each SMT query is bounded by a per-query timeout so that undecidable nonlinear goals return `unknown` instead of hanging.

### Environment Variables (values are case insensitive)

| var             | default when absent | possible values     | description                  |
|-----------------|---------------------|---------------------|------------------------------|
| `RAPX_LOG`       | info                | trace, debug, info, warn | verbosity of logging   |
| `RAPX_CLEAN`     | true                | true, false         | run cargo clean before check |
| `RAPX_RECURSIVE` | none                | none, shallow, deep | scope of packages to check   |
| `RAPXFLAGS`      | (unset)             | CLI arguments       | arguments passed to `rapx` binary directly |

For `RAPX_RECURSIVE`:
* `none`: check for current folder
* `shallow`: check for current workspace members
* `deep`: check for all workspaces from current folder

NOTE: for `shallow` or `deep`, rapx will enter each member folder to do the check.

If RAPx gets stuck after executing `cargo clean`, try manually downloading metadata dependencies by running `cargo metadata`.

| Crate | Status | Link |
|-------|--------|------|
| aliasable-0.1.3 | Confirmed | [avitex/rust-aliasable#9](https://github.com/avitex/rust-aliasable/issues/9) |
| arrow-buffer-57.2.0 | Confirmed | [apache/arrow-rs#9286](https://github.com/apache/arrow-rs/issues/9286) |
| arrow-buffer-57.2.1 | Confirmed | [apache/arrow-rs#9287](https://github.com/apache/arrow-rs/issues/9287) |
| compact_str-0.9.0 | Confirmed | [ParkMyCar/compact_str#452](https://github.com/ParkMyCar/compact_str/issues/452) |
| pxfm-0.1.28 | Confirmed | [awxkee/pxfm#87](https://github.com/awxkee/pxfm/issues/87) |
| pxfm-0.1.28 | Confirmed | [awxkee/pxfm#88](https://github.com/awxkee/pxfm/issues/88) |
| str_stack-0.1.0 | Confirmed | [Stebalien/str_stack#4](https://github.com/Stebalien/str_stack/issues/4) |
| redox_syscall-0.7.3 | Confirmed | contacted by email |
| orbclient-0.3.54 | Confirmed | contacted by email |
| bitmaps-3.2.1 | Pending | [bodil/bitmaps#33](https://github.com/bodil/bitmaps/issues/33) |
| widestring-1.2.1 | Pending | [VoidStarKat/widestring-rs#51](https://github.com/VoidStarKat/widestring-rs/issues/51) |
| quick-protobuf-0.8.1 | Pending | [tafia/quick-protobuf#272](https://github.com/tafia/quick-protobuf/issues/272) |