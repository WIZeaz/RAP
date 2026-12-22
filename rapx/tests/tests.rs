#![allow(clippy::bool_assert_comparison)]
use fs4::fs_std::FileExt;
use insta::assert_snapshot;
use serde_value::Value;
use std::collections::HashMap;
use std::ffi::OsString;
use std::fs::File;
use std::path::{Path, PathBuf};
use std::process::Command;

fn project_path(dir: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join(dir)
}

/// Count `  Path [` lines inside a function's output block.
fn path_count_for(output: &str, fn_name: &str) -> usize {
    let header = format!("Function: \"{}\":", fn_name);
    let mut in_block = false;
    let mut count = 0;
    for line in output.lines() {
        if line.contains(&header) {
            in_block = true;
            continue;
        }
        if in_block {
            if line.contains("Function:") {
                break;
            }
            if line.trim().starts_with("Path [") {
                count += 1;
            }
        }
    }
    count
}

struct LockGuard {
    file: std::fs::File,
}

impl LockGuard {
    fn new(path: PathBuf) -> Self {
        let file = File::create(&path).expect("Failed to create lock file");
        file.lock_exclusive().expect("Failed to acquire lock");
        Self { file }
    }
}

impl Drop for LockGuard {
    fn drop(&mut self) {
        let _ = self.file.unlock();
        // The lock file is deliberately left on disk: unlinking it breaks
        // mutual exclusion, because a concurrent `File::create` then locks a
        // fresh inode while another test still holds the unlinked one — two
        // `cargo rapx` runs would share one fixture directory and interleave.
    }
}

#[inline(always)]
fn run_with_env(dir: &str, args: &[&str], env: &[(&str, &str)]) -> String {
    run_fixture(dir, args, env, false)
}

fn run_with_watchdog(dir: &str, args: &[&str]) -> String {
    run_fixture(dir, args, &[], true)
}

fn run_fixture(dir: &str, args: &[&str], env: &[(&str, &str)], watchdog: bool) -> String {
    let project_path = project_path(dir);
    let _lock = LockGuard::new(project_path.join(".rapx-test.lock"));

    // Cargo's fingerprint does not include the rapx binary itself; touch the
    // fixture source so the analysis actually reruns instead of silently
    // hitting a fresh cache and producing no output.
    for src in ["src/lib.rs", "src/main.rs"] {
        let src = project_path.join(src);
        if src.exists() {
            std::fs::File::options()
                .write(true)
                .open(&src)
                .expect("open fixture src failed")
                .set_modified(std::time::SystemTime::now())
                .expect("touch fixture src failed");
        }
    }

    let mut command = cargo_rapx_command();
    if watchdog {
        // The analyzer runs under Cargo; bound the entire process group.
        let mut timeout = Command::new("timeout");
        timeout
            .args(["-k", "5s", "30s"])
            .arg(command.get_program())
            .args(command.get_args())
            .envs(
                command
                    .get_envs()
                    .filter_map(|(key, value)| value.map(|value| (key, value))),
            );
        command = timeout;
    }
    for (key, value) in env {
        command.env(key, value);
    }
    let output = command
        .args(args)
        .current_dir(&project_path)
        .output()
        .expect("Failed to execute cargo rapx");

    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    if watchdog {
        assert!(
            output.status.success(),
            "{dir} exited with {}:\n{stderr}",
            output.status
        );
    }
    assert_no_parse_error(&stderr);
    stderr
}

#[inline(always)]
fn run_with_args(dir: &str, args: &[&str]) -> String {
    run_with_env(dir, args, &[])
}

/// Every test case runs through `run_with_args`; a RAPx attribute that fails to
/// parse is only logged and then silently dropped, which would otherwise let a
/// regression (like a broken `#[rapx::invariant(...)]`) go unnoticed while the
/// function still verifies as SOUND. Fail hard here instead.
fn assert_no_parse_error(output: &str) {
    assert!(
        !output.contains("Failed to parse RAPx"),
        "RAPx attribute parse error detected (a contract was silently dropped):\n{output}"
    );
}

fn cargo_rapx_command() -> Command {
    if let Some(path) = option_env!("CARGO_BIN_EXE_cargo-rapx") {
        let path = PathBuf::from(path);
        let mut command = Command::new(&path);
        command.arg("rapx");
        prepend_local_bin_to_path(&mut command, path.parent());
        return command;
    }

    let mut command = Command::new("cargo");
    command.arg("rapx");
    command
}

fn prepend_local_bin_to_path(command: &mut Command, cargo_rapx_dir: Option<&Path>) {
    let local_rapx_dir = option_env!("CARGO_BIN_EXE_rapx")
        .and_then(|path| PathBuf::from(path).parent().map(Path::to_path_buf))
        .or_else(|| cargo_rapx_dir.map(Path::to_path_buf));
    let Some(local_rapx_dir) = local_rapx_dir else {
        return;
    };

    let mut paths = vec![local_rapx_dir];
    if let Some(path) = std::env::var_os("PATH") {
        paths.extend(std::env::split_paths(&path));
    }
    if let Ok(path) = std::env::join_paths(paths) {
        command.env("PATH", OsString::from(path));
    }
}

fn assert_contain(output: &str, pattern: &str) {
    assert!(
        output.contains(pattern),
        "Missing pattern:\n{}\nFull output:\n{}",
        pattern,
        output
    );
}

fn assert_not_contain(output: &str, pattern: &str) {
    assert!(
        !output.contains(pattern),
        "Unexpected pattern:\n{}\nFull output:\n{}",
        pattern,
        output
    );
}

const CHECK_UAF_CMD: &[&str] = &["check", "-f"];
const AUDIT_UNSAFE_APIS_CMD: &[&str] = &["extract", "unsafe-apis"];
const ANALYZE_ADG_CMD: &[&str] = &["analyze", "adg", "--dump", "api_graph.yml"];
const TESTGEN_CMD: &[&str] = &["test"];

// ================Dangling Pointer Detection Test=====================
#[test]
fn test_dangling_min() {
    let output = run_with_args("uaf/dangling_min", CHECK_UAF_CMD);
    assert_contain(
        &output,
        "Dangling pointer detected in function \"create_vec\"",
    );
}

fn assert_unproved_exclusive(output: &str, function: &str, allowed: &[&str]) {
    assert_unproved_exclusive_with_result(output, function, allowed, "UNSOUND");
}

fn assert_function_result(output: &str, function: &str, result_pat: &str) {
    assert_contain(output, &format!("function: {function}"));
    let block = extract_block_after(output, &format!("function: {function}"));
    assert!(
        block.contains(&format!("result: {result_pat}")),
        "Expected result: {result_pat} for {function}\nBlock:\n{block}"
    );
}

/// Like assert_unproved_exclusive but expects a different result string (e.g. "HAZARD").
fn assert_unproved_exclusive_with_result(
    output: &str,
    function: &str,
    allowed: &[&str],
    result_pat: &str,
) {
    assert_contain(output, &format!("function: {function}"));
    let block = extract_block_after(output, &format!("function: {function}"));

    // At least the primary (first) property must appear as Failed/Unknown.
    // Hazard properties are printed with a [hazard] prefix; match either form.
    if let Some(primary) = allowed.first() {
        let matches_plain = block.contains(&format!("{primary} | Failed"))
            || block.contains(&format!("{primary} | Unknown"));
        let matches_hazard = block.contains(&format!("[hazard] {primary} | Failed"))
            || block.contains(&format!("[hazard] {primary} | Unknown"));
        let matches_option = block.contains(&format!("[option] {primary} | Failed"))
            || block.contains(&format!("[option] {primary} | Unknown"));
        assert!(
            matches_plain || matches_hazard || matches_option,
            "Expected {primary} | Failed/Unknown for {function}\nBlock:\n{block}"
        );
    }

    // No property outside the allowed set may appear as Failed/Unknown.
    let mut actual: Vec<&str> = Vec::new();
    for line in block.lines() {
        for sfx in ["| Failed", "| Unknown"] {
            let Some(idx) = line.find(sfx) else { continue };
            // Skip [option] and [hazard] lines — they don't count as unproved preconditions.
            let prefix = line[..idx].trim_end();
            if prefix.contains("[hazard]") || prefix.contains("[option]") {
                continue;
            }
            let prop = prefix.rsplit(' ').next().unwrap_or("");
            if !prop.is_empty() && prop != "Unknown" {
                actual.push(prop);
            }
        }
    }
    actual.sort();
    actual.dedup();
    let unexpected: Vec<_> = actual.iter().filter(|p| !allowed.contains(p)).collect();
    assert!(
        unexpected.is_empty(),
        "Unexpected Failed/Unknown for {function}: {unexpected:?}\nAllowed: {allowed:?}\nBlock:\n{block}"
    );
    assert_contain(output, &format!("result: {result_pat}"));
}

fn extract_block_after<'a>(text: &'a str, marker: &str) -> &'a str {
    let Some(pos) = text.find(marker) else {
        return "";
    };
    let rest = &text[pos + marker.len()..];
    match rest.find("function: ") {
        Some(end) => &rest[..end],
        None => rest,
    }
}

const CMD_CHECK_UAF: &[&str] = &["check", "-f"];
const CMD_CHECK_MEMLEAK: &[&str] = &["check", "-m"];
const CMD_ANALYZE_ALIAS: &[&str] = &["analyze", "alias"];
const CMD_ANALYZE_ALIAS_MFP: &[&str] = &["analyze", "alias", "--strategy", "mfp"];
const CMD_ANALYZE_HEAPOWNER: &[&str] = &["analyze", "heapowner"];
const CMD_ANALYZE_PATHS: &[&str] = &["analyze", "paths"];
const CMD_ANALYZE_PATHS_REPEAT_1: &[&str] = &["analyze", "paths", "--postfix-repeat", "1"];
const CMD_ANALYZE_PATHS_REPEAT_2: &[&str] = &["analyze", "paths", "--postfix-repeat", "2"];
const CMD_ANALYZE_SAFETYFLOW: &[&str] = &["analyze", "safetyflow"];
const CMD_ANALYZE_SSA: &[&str] = &["analyze", "ssa"];
const CMD_ANALYZE_RANGE: &[&str] = &["analyze", "range"];
const CMD_ANALYZE_CALLGRAPH: &[&str] = &["analyze", "callgraph"];
const CMD_ANALYZE_ADG: &[&str] = &["analyze", "adg", "--dump", "api_graph.yml"];
const CMD_ANALYZE_ADG_JSON: &[&str] = &["analyze", "adg", "--dump", "api_graph.json"];
const CMD_ANALYZE_CONTRACT: &[&str] = &["analyze", "contract"];
const CMD_ANALYZE_CONTRACT_NO_SANITIZE: &[&str] = &["analyze", "contract", "--disable-sanitize"];
const CMD_ANALYZE_CONTRACT_GLOB: &[&str] = &["analyze", "contract", "--glob", "*via_helper*"];
const CMD_ANALYZE_CONTRACT_DUMP: &[&str] = &["analyze", "contract", "--dump", "api_contracts.json"];
const CMD_ANALYZE_CONTRACT_STATS_DUMP: &[&str] =
    &["analyze", "contract", "--dump", "api_contracts_stats.json"];
const CMD_ANALYZE_CONTRACT_NO_SANITIZE_STATS_DUMP: &[&str] = &[
    "analyze",
    "contract",
    "--disable-sanitize",
    "--dump",
    "api_contracts_raw_stats.json",
];
const CMD_ANALYZE_CONTRACT_MONO: &[&str] =
    &["analyze", "contract", "--mono", "--glob", "*read_generic*"];
const CMD_ANALYZE_CONTRACT_MONO_DUMP: &[&str] = &[
    "analyze",
    "contract",
    "--mono",
    "--glob",
    "*read_generic*",
    "--dump",
    "api_contracts.json",
];
const CMD_ANALYZE_MUTATION: &[&str] = &["analyze", "mutation"];
const CMD_ANALYZE_MUTATION_GLOB: &[&str] = &["analyze", "mutation", "--glob", "*direct*"];
const CMD_ANALYZE_MUTATION_DUMP: &[&str] = &["analyze", "mutation", "--dump", "api_mutations.json"];
const CMD_ANALYZE_MUTATION_MONO: &[&str] =
    &["analyze", "mutation", "--mono", "--glob", "*write_generic*"];
const CMD_ANALYZE_MUTATION_MONO_DUMP: &[&str] = &[
    "analyze",
    "mutation",
    "--mono",
    "--glob",
    "*write_generic*",
    "--dump",
    "api_mutations.json",
];
const CMD_VERIFY_SCAN: &[&str] = &["verify", "--mode", "scan"];

// ── Verify backend ──────────────────────────────────────────────
const CMD_VERIFY_TARGETED: &[&str] = &["verify", "--mode", "targeted"];
const CMD_VERIFY_REPEAT_1: &[&str] = &["verify", "--mode", "targeted", "--postfix-repeat", "1"];
const CMD_VERIFY_REPEAT_2: &[&str] = &["verify", "--mode", "targeted", "--postfix-repeat", "2"];
const CMD_VERIFY_SKIP_INVARIANT: &[&str] = &["verify", "--skip-invariant"];
const CMD_VERIFY_TARGETED_SKIP_INVARIANT: &[&str] =
    &["verify", "--mode", "targeted", "--skip-invariant"];

macro_rules! verify_sound {
    ($dir:literal, $func:literal) => {{
        let output = $crate::run_with_args($dir, CMD_VERIFY_TARGETED);
        $crate::assert_contain(&output, concat!("function: ", $func));
        $crate::assert_contain(&output, "result: SOUND");
    }};
}

macro_rules! verify_unsound {
    ($dir:literal, $func:literal, $prop:literal) => {{
        let output = $crate::run_with_args($dir, CMD_VERIFY_TARGETED);
        $crate::assert_unproved_exclusive(&output, $func, &[$prop]);
    }};
}

macro_rules! sound_tests {
    ($($name:ident: $dir:literal => $func:literal),* $(,)?) => {
        $(
            #[test]
            fn $name() {
                verify_sound!($dir, $func);
            }
        )*
    };
}

macro_rules! unsound_tests {
    ($($name:ident: $dir:literal => $func:literal => $prop:literal),* $(,)?) => {
        $(
            #[test]
            fn $name() {
                verify_unsound!($dir, $func, $prop);
            }
        )*
    };
}

macro_rules! verify_unsound_hazard {
    ($dir:literal, $func:literal, $prop:literal) => {{
        let output = $crate::run_with_args($dir, CMD_VERIFY_TARGETED);
        $crate::assert_unproved_exclusive_with_result(&output, $func, &[$prop], "UNSOUND");
    }};
}

macro_rules! unsound_hazard_tests {
    ($($name:ident: $dir:literal => $func:literal => $prop:literal),* $(,)?) => {
        $(
            #[test]
            fn $name() {
                verify_unsound_hazard!($dir, $func, $prop);
            }
        )*
    };
}

macro_rules! check_contain_test {
    ($name:ident, $dir:literal, $cmd:ident, $pattern:literal) => {
        #[test]
        fn $name() {
            let output = run_with_args($dir, $cmd);
            assert_contain(&output, $pattern);
        }
    };
}

macro_rules! check_not_contain_test {
    ($name:ident, $dir:literal, $cmd:ident, $pattern:literal) => {
        #[test]
        fn $name() {
            let output = run_with_args($dir, $cmd);
            assert_not_contain(&output, $pattern);
        }
    };
}

include!("suites/check.rs");
include!("suites/analyze.rs");
include!("suites/verify_units.rs");
include!("suites/verify_cases.rs");
include!("suites/opt.rs");

#[test]
fn all_fixture_dirs_tested() {
    let all_sources = [
        include_str!("suites/check.rs"),
        include_str!("suites/analyze.rs"),
        include_str!("suites/verify_units.rs"),
        include_str!("suites/verify_cases.rs"),
        include_str!("suites/opt.rs"),
    ]
    .concat();

    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests");
    let categories: &[&str] = &["check", "analyze", "verify_units", "verify_cases", "opt"];

    let mut missing = Vec::new();
    for cat in categories {
        let cat_dir = root.join(cat);
        if !cat_dir.is_dir() {
            continue;
        }
        for entry in std::fs::read_dir(&cat_dir).expect("read dir failed") {
            let entry = entry.expect("read entry failed");
            let name = entry.file_name();
            let dir_path = format!("{}/{}", cat, name.to_str().unwrap());
            if !entry.file_type().expect("file_type failed").is_dir() {
                continue;
            }
            if !all_sources.contains(&dir_path) {
                missing.push(dir_path);
            }
        }
    }
    assert!(
        missing.is_empty(),
        "Fixture directories not referenced in any test:\n  {}",
        missing.join("\n  ")
    );
}

#[test]
fn std_contracts_valid() {
    let json = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("src/verify/contract/assets/std-api-requires.json"),
    )
    .expect("failed to read contracts JSON");
    let db: std::collections::HashMap<String, Vec<serde_json::Value>> =
        serde_json::from_str(&json).expect("failed to parse contracts JSON");

    for (key, entries) in &db {
        for entry in entries {
            if entry.get("any").is_some() {
                assert!(
                    entry["any"].is_array(),
                    "{key}: any entry missing 'any' array"
                );
            } else {
                assert!(entry["tag"].is_string(), "{key}: missing or invalid tag");
                assert!(entry["args"].is_array(), "{key}: missing or invalid args");
            }
        }
    }
    assert!(!db.is_empty(), "contract database is empty");
}

#[test]
fn test_extract_unsafe_apis() {
    let output = run_with_args("extract/unsafe_apis_test", AUDIT_UNSAFE_APIS_CMD);
    assert_contain(&output, "\"name\"");
    assert_contain(&output, "\"deref_raw\"");
    assert_contain(&output, "\"safety_doc\"");
    assert_contain(&output, "The pointer must be valid and non-null.");
}

#[test]
fn test_adg_bug() {
    // This test pass if don't panic (e.g., stack overflow) during ADG construction and resolution.
    let _ = run_with_args("adg/bug-regression", ANALYZE_ADG_CMD);
}

#[test]
fn test_adg_simple_graph() {
    let _ = run_with_args("adg/simple-graph", ANALYZE_ADG_CMD);
    let graph_str = std::fs::read_to_string(project_path("adg/simple-graph").join("api_graph.yml"))
        .expect("read api_graph.yml fail");
    assert_snapshot!(graph_str);
}

#[test]
fn test_adg_doc_graph() {
    let _ = run_with_args("adg/doc-graph", ANALYZE_ADG_CMD);
    let graph_str = std::fs::read_to_string(project_path("adg/doc-graph").join("api_graph.yml"))
        .expect("read api_graph.yml fail");
    assert_snapshot!(graph_str);
}

#[test]
fn test_testgen_ub_reduce_without_clean() {
    let fixture = project_path("testgen/ub-reduce");
    let output = run_with_args("testgen/ub-reduce", TESTGEN_CMD);
    assert_contain(&output, "this may indicate a UB bug detected");
    assert_contain(&output, "try reducing line 6...fail :(");

    let poc = fixture.join("testgen/poc/case0");
    let original = std::fs::read_to_string(poc.join("src/main.rs.orig")).unwrap();
    let reduced = std::fs::read_to_string(poc.join("src/main.rs")).unwrap();
    assert!(original.matches("trigger").count() > 1);
    assert_eq!(reduced.matches("trigger").count(), 1);
    assert!(reduced.len() < original.len());

    // A fresh target proves that the reduced source, not a stale Miri runner,
    // still triggers the same UB.
    let reproduce_target = fixture.join("testgen/target/reproduce");
    assert!(!reproduce_target.exists());
    let output = Command::new("cargo")
        .args(["miri", "run", "--offline"])
        .current_dir(&poc)
        .env("CARGO_TARGET_DIR", reproduce_target)
        .env("MIRIFLAGS", "-Zmiri-ignore-leaks -Zmiri-tree-borrows")
        .env("RUSTFLAGS", "-Awarnings")
        .env_remove("RUSTC_WRAPPER")
        .output()
        .expect("rerun reduced PoC with Miri");
    assert_eq!(output.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_contain(&stderr, "Undefined Behavior");
    assert_contain(&stderr, "null pointer");

    let _ = std::fs::remove_dir_all(fixture.join("testgen"));
    let _ = std::fs::remove_file(fixture.join("adg_stats.json"));
}

fn assert_lifesonar_result(project_path: impl AsRef<Path>) {
    let str = std::fs::read_to_string(project_path.as_ref().join("testgen").join("stats.yaml"))
        .expect("read stats.yaml fail");
    let Value::Map(map) = serde_yaml::from_str(&str).expect("parse stats.yaml fail") else {
        panic!("Expected 'results' to be a map in stats.yaml");
    };
    let key = Value::String("results".to_string());
    let results: HashMap<String, usize> = map
        .get(&key)
        .expect("cannot find `results` entry")
        .clone()
        .deserialize_into()
        .expect("deserialize `results` fail");
    assert_eq!(results.get("success"), Some(&1));
}

#[test]
fn test_lifesonar_no_std() {
    let _ = run_with_args("testgen/no-std", TESTGEN_CMD);
    assert_lifesonar_result(project_path("testgen/no-std"));
}

#[test]
fn test_lifesonar_opaque_type() {
    let _ = run_with_args("testgen/opaque-type", TESTGEN_CMD);
    assert_lifesonar_result(project_path("testgen/opaque-type"));
}

#[test]
fn test_lifesonar_reexport() {
    let fixture = project_path("testgen/reexport");
    run_with_watchdog("testgen/reexport", TESTGEN_CMD);
    // Check every candidate regardless of which calls the generator samples.
    let graph = std::fs::read_to_string(fixture.join("testgen/api_graph.dot")).unwrap();
    assert_contain(&graph, "a::bar");
    assert_contain(&graph, "b::foob");
    assert_contain(&graph, "::visible");
    assert_not_contain(&graph, "a::foo");
    assert_not_contain(&graph, "::hidden");
    assert_lifesonar_result(&fixture);

    let _ = std::fs::remove_dir_all(fixture.join("testgen"));
    let _ = std::fs::remove_file(fixture.join("adg_stats.json"));
}

#[test]
fn test_testgen_contract_score_matches() {
    let output = run_with_env(
        "testgen/contract-score",
        TESTGEN_CMD,
        &[(
            "RAPX_TESTGEN_SCRIPT",
            "let v0 = make(); set_a(v0); need_a(v0); need_both(v0); need_whole(v0); need_a(_)",
        )],
    );
    assert_contain(&output, "[contract-score] let v0 = make(): matches=0");
    assert_contain(&output, "[contract-score] set_a(v0): matches=0");
    // Each ptr::read has six distinct contracts on its field. Only set_a
    // still supplies a, while make still supplies b.
    assert_contain(
        &output,
        "[contract-score] need_a(v0): matches=6, multiplier=7.000000",
    );
    assert_contain(&output, "[mri] need_a(v0): set_a [1->1] Init");
    assert!(!output.contains("[mri] need_a(v0): make"));
    assert_contain(
        &output,
        "[contract-score] need_both(v0): matches=12, multiplier=13.000000",
    );
    assert_contain(&output, "[mri] need_both(v0): make [0->1] Init");
    assert_contain(&output, "[mri] need_both(v0): set_a [1->1] Init");
    assert_contain(
        &output,
        "[contract-score] need_whole(v0): matches=0, multiplier=1.000000",
    );
    assert_contain(
        &output,
        "[contract-score] need_a(_): matches=0, multiplier=1.000000",
    );
}

#[test]
fn test_testgen_contract_score_argument_identity() {
    let output = run_with_env(
        "testgen/contract-score",
        TESTGEN_CMD,
        &[(
            "RAPX_TESTGEN_SCRIPT",
            "let v0 = make(); need_second_a(v0, _); need_second_a(_, v0)",
        )],
    );
    assert_contain(&output, "[contract-score] need_second_a(v0, _): matches=0");
    assert_contain(&output, "[contract-score] need_second_a(_, v0): matches=6");
    assert_contain(&output, "[mri] need_second_a(_, v0): make [0->2] Init");
}

#[test]
fn test_testgen_mri_includes_non_contract_parameter_pairs() {
    let output = run_with_env(
        "testgen/contract-score",
        TESTGEN_CMD,
        &[(
            "RAPX_TESTGEN_SCRIPT",
            "let a = make(); let b = make(); need_second_a(a, a); need_second_a(b, a); need_second_a(a, b)",
        )],
    );
    // Only parameter 2 has contracts. Changing the shared first parameter
    // changes the interaction, while changing only the call site does not.
    assert_contain(&output, "[mri] need_second_a(a, a): make [0->1,0->2] Init");
    assert_contain(
        &output,
        "[mri-coverage] need_second_a(a, a): count=6, delta=6, covered=6",
    );
    assert_contain(
        &output,
        "[mri-coverage] need_second_a(b, a): count=6, delta=6, covered=12",
    );
    assert_contain(
        &output,
        "[mri-coverage] need_second_a(a, b): count=6, delta=0, covered=12",
    );
}

#[test]
fn test_testgen_may_write_paths() {
    let output = run_with_env(
        "testgen/mutation-info",
        TESTGEN_CMD,
        &[(
            "RAPX_TESTGEN_SCRIPT",
            "let out = make_outer(); let s = make(); set_nested(s, out); set_elements(out); set_parts(out)",
        )],
    );
    // Keep the original input number and the field chain through the helper call.
    assert_contain(
        &output,
        "[stmt-comment] mutation: v1[pair, b] => set_nested@arg2\n",
    );
    // Two indexed writes map to the same container in the field model.
    assert_contain(
        &output,
        "[stmt-comment] mutation: v1[cells] => set_elements@arg1\n",
    );
    // All fields of the generic struct, including pair.a and pair.b, are written.
    assert_contain(&output, "[mutation-info] v1: [] => set_parts@arg1\n");
}

#[test]
fn test_testgen_mutation_info_reads_preserve_records() {
    let output = run_with_env(
        "testgen/mutation-info",
        TESTGEN_CMD,
        &[(
            "RAPX_TESTGEN_SCRIPT",
            "let v0 = make(); set_a(v0); read_a(v0)",
        )],
    );
    assert_contain(
        &output,
        "[mutation-info] v1: [] => make@ret, [a] => set_a@arg1",
    );
}

/// Mutation tracking: field-sensitive records distinguish `.a` from `.b`, and
/// the return value of `make` is recorded as the origin of the whole variable.
#[test]
fn test_testgen_mutation_info_fields() {
    let output = run_with_env(
        "testgen/mutation-info",
        TESTGEN_CMD,
        &[(
            "RAPX_TESTGEN_SCRIPT",
            "let v0 = make(); set_a(v0); set_b(v0)",
        )],
    );
    assert_contain(
        &output,
        "[mutation-info] v1: [] => make@ret, [a] => set_a@arg1, [b] => set_b@arg1",
    );
    assert_contain(&output, "[stmt-comment] mutation: v1[] => make@ret");
    assert_contain(&output, "[stmt-comment] mutation: v1[a] => set_a@arg1");
    assert_contain(&output, "[stmt-comment] mutation: v1[b] => set_b@arg1");
}

/// Mutation tracking: a whole-pointee write overwrites all field-level records
/// under it (parent write absorbs child records).
#[test]
fn test_testgen_mutation_info_overwrite() {
    let output = run_with_env(
        "testgen/mutation-info",
        TESTGEN_CMD,
        &[(
            "RAPX_TESTGEN_SCRIPT",
            "let v0 = make(); set_a(v0); set_b(v0); set_whole(v0)",
        )],
    );
    assert_contain(&output, "[stmt-comment] mutation: v1[] => set_whole@arg1");
    // The final dump must have exactly one entry for v1 (the whole write
    // absorbed the earlier field records); per-call comments above still
    // legitimately mention the earlier APIs.
    let dump_line = output
        .lines()
        .find(|l| l.contains("[mutation-info] v1:"))
        .expect("missing v1 mutation dump");
    assert!(
        dump_line.ends_with("[mutation-info] v1: [] => set_whole@arg1"),
        "unexpected v1 dump line: {dump_line}"
    );
}

#[test]
fn test_testgen_mri_coverage_tracks_changes_in_source() {
    let output = run_with_env(
        "testgen/contract-score",
        TESTGEN_CMD,
        &[(
            "RAPX_TESTGEN_SCRIPT",
            "let v0 = make(); need_a(v0); set_a(v0); need_a(v0); set_a(v0); need_a(v0)",
        )],
    );
    // Repeating set_a at a different statement index preserves the same (I, c).
    for (delta, covered) in [(6, 6), (6, 12), (0, 12)] {
        assert_contain(
            &output,
            &format!("[mri-coverage] need_a(v0): count=6, delta={delta}, covered={covered}"),
        );
    }
}

#[test]
fn test_testgen_compiled_coverage_reports() {
    let fixture = project_path("testgen/contract-score");
    let dir = fixture.join("testgen");
    run_with_args("testgen/contract-score", TESTGEN_CMD);
    let yaml: serde_yaml::Value =
        serde_yaml::from_str(&std::fs::read_to_string(dir.join("stats.yaml")).unwrap()).unwrap();
    let rows: Vec<HashMap<String, usize>> = csv::Reader::from_path(dir.join("stats.csv"))
        .unwrap()
        .deserialize()
        .map(Result::unwrap)
        .collect();
    let report = std::fs::read_to_string(dir.join("miri_report.txt")).unwrap();
    let _ = std::fs::remove_dir_all(dir);
    let _ = std::fs::remove_file(fixture.join("adg_stats.json"));

    // The first program selects make -> need_a. Two calls per program leave
    // no room for a second producer, even when the second program differs.
    assert_eq!(yaml["results"]["success"], 2);
    assert_eq!(rows.len(), 2);
    for key in ["num_covered_contracts", "num_covered_mris"] {
        assert_eq!(yaml[key], 6);
        assert_eq!(rows[0][key], 6);
        assert_eq!(rows[1][key], 6);
    }
    assert_contain(&report, "# covered contracts = 6\n");
    assert_contain(&report, "# covered MRIs = 6\n");
}
