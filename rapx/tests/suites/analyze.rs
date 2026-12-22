fn assert_any(output: &str, patterns: &[&str], msg: &str, full: &str) {
    for p in patterns {
        if output.contains(p) {
            return;
        }
    }
    panic!("{}: tried {:?}\nFull output:\n{}", msg, patterns, full);
}

// ===============Alias(MOP) Analysis Tests==============
#[test]
fn alias_01_mop() {
    let output = run_with_args("analyze/alias_1", CMD_ANALYZE_ALIAS);
    assert_any(
        &output,
        &["(0.0,1)", "(0,1)"],
        "Missing (0.0,1) or (0,1) for alias_1",
        &output,
    );
}

#[test]
fn alias_02_mop() {
    let output = run_with_args("analyze/alias_2", CMD_ANALYZE_ALIAS);
    assert_any(
        &output,
        &["(0.0,1)", "(0,1)"],
        "Missing (0.0,1) or (0,1) for alias_2",
        &output,
    );
}

#[test]
fn alias_03_mop() {
    let output = run_with_args("analyze/alias_3", CMD_ANALYZE_ALIAS);
    assert_contain(&output, "foo\": null");
}

#[test]
fn alias_04_mop() {
    let output = run_with_args("analyze/alias_4", CMD_ANALYZE_ALIAS);
    let has_either = (output.contains("(0,1.1)") && output.contains("(0,1.0)"))
        || (output.contains("(0,1.0)") && output.contains("(0,1.1)"));
    assert!(
        has_either,
        "Missing alias field variations\nFull output:\n{}",
        output
    );
}

#[test]
fn alias_05_mop() {
    let output = run_with_args("analyze/alias_5", CMD_ANALYZE_ALIAS);
    assert_any(
        &output,
        &["(0.0,1.0)", "(0.0,1)"],
        "Missing alias for alias_5",
        &output,
    );
}

#[test]
fn alias_06_mop() {
    let output = run_with_args("analyze/alias_6", CMD_ANALYZE_ALIAS);
    assert_any(&output, &["(0,1)"], "Missing (0,1) for alias_6", &output);
}

#[test]
fn alias_07_mop() {
    let output = run_with_args("analyze/alias_7", CMD_ANALYZE_ALIAS);
    assert_any(&output, &["(0,1)"], "Missing (0,1) for alias_7", &output);
}

#[test]
fn alias_08_mop() {
    let output = run_with_args("analyze/alias_8", CMD_ANALYZE_ALIAS);
    assert_any(
        &output,
        &["(0,1)", "(0,2)"],
        "Missing (0,1) or (0,2) for alias_8",
        &output,
    );
}

#[test]
fn alias_09_mop() {
    let output = run_with_args("analyze/alias_9", CMD_ANALYZE_ALIAS);
    assert_any(&output, &["(0,1)"], "Missing (0,1) for alias_9", &output);
}

#[test]
fn alias_10_mop() {
    let output = run_with_args("analyze/alias_10", CMD_ANALYZE_ALIAS);
    assert_any(
        &output,
        &["(0.0,1.0)", "(0.0,1)"],
        "Missing alias for alias_10",
        &output,
    );
}

#[test]
fn alias_11_mop() {
    let output = run_with_args("analyze/alias_11", CMD_ANALYZE_ALIAS);
    assert_any(
        &output,
        &["(0.0,1.0)", "(0.0,1)"],
        "Missing alias for alias_11",
        &output,
    );
}

// ===============Alias(MFP) Analysis Tests==============
#[test]
fn alias_01_mfp() {
    let output = run_with_args("analyze/alias_1", CMD_ANALYZE_ALIAS_MFP);
    assert_any(
        &output,
        &["(0.0,1)", "(0,1)"],
        "Missing (0.0,1) or (0,1) for alias_1",
        &output,
    );
}

#[test]
fn alias_02_mfp() {
    let output = run_with_args("analyze/alias_2", CMD_ANALYZE_ALIAS_MFP);
    assert_any(
        &output,
        &["(0.0,1)", "(0,1)"],
        "Missing (0.0,1) or (0,1) for alias_2",
        &output,
    );
}

#[test]
fn alias_03_mfp() {
    let output = run_with_args("analyze/alias_3", CMD_ANALYZE_ALIAS_MFP);
    assert_contain(&output, "foo\": null");
}

#[test]
fn alias_04_mfp() {
    let output = run_with_args("analyze/alias_4", CMD_ANALYZE_ALIAS_MFP);
    let has_either = (output.contains("(0,1.1)") && output.contains("(0,1.0)"))
        || (output.contains("(0,1.0)") && output.contains("(0,1.1)"));
    assert!(
        has_either,
        "Missing alias field variations\nFull output:\n{}",
        output
    );
}

#[test]
fn alias_05_mfp() {
    let output = run_with_args("analyze/alias_5", CMD_ANALYZE_ALIAS_MFP);
    assert_any(
        &output,
        &["(0.0,1.0)", "(0.0,1)"],
        "Missing alias for alias_5",
        &output,
    );
}

#[test]
fn alias_06_mfp() {
    let output = run_with_args("analyze/alias_6", CMD_ANALYZE_ALIAS_MFP);
    assert_any(&output, &["(0,1)"], "Missing (0,1) for alias_6", &output);
}

#[test]
fn alias_07_mfp() {
    let output = run_with_args("analyze/alias_7", CMD_ANALYZE_ALIAS_MFP);
    assert_any(&output, &["(0,1)"], "Missing (0,1) for alias_7", &output);
}

#[test]
fn alias_08_mfp() {
    let output = run_with_args("analyze/alias_8", CMD_ANALYZE_ALIAS_MFP);
    assert_any(
        &output,
        &["(0,1)", "(0,2)"],
        "Missing (0,1) or (0,2) for alias_8",
        &output,
    );
}

#[test]
fn alias_09_mfp() {
    let output = run_with_args("analyze/alias_9", CMD_ANALYZE_ALIAS_MFP);
    assert_any(&output, &["(0,1)"], "Missing (0,1) for alias_9", &output);
}

#[test]
fn alias_10_mfp() {
    let output = run_with_args("analyze/alias_10", CMD_ANALYZE_ALIAS_MFP);
    assert_any(
        &output,
        &["(0.0,1.0)", "(0.0,1)"],
        "Missing alias for alias_10",
        &output,
    );
}

#[test]
fn alias_11_mfp() {
    let output = run_with_args("analyze/alias_11", CMD_ANALYZE_ALIAS_MFP);
    assert_any(
        &output,
        &["(0.0,1.0)", "(0.0,1)"],
        "Missing alias for alias_11",
        &output,
    );
}

// ===============HeapOwnership Analysis Tests==============
#[test]
fn heapowner_cell() {
    let output = run_with_args("analyze/heapowner_cell", CMD_ANALYZE_HEAPOWNER);
    for pattern in [
        "Cell\": False, <1>",
        "RefCell\": False, <1>",
        "UnsafeCell\": False, <1>",
        "Rc\": True, <1,1>",
        "Arc\": True, <1,1>",
        "UniqueRc\": True, <1,1>",
    ] {
        assert_contain(&output, pattern);
    }
}

#[test]
fn heapowner_collections() {
    let output = run_with_args("analyze/heapowner_collections", CMD_ANALYZE_HEAPOWNER);
    for pattern in [
        "Unique\": True, <0>",
        "Box\": True, <0,1>",
        "Vec\": True, <0,1>",
        "String\": True, <>",
        "LinkedList\": True, <1,1>",
    ] {
        assert_contain(&output, pattern);
    }
    #[cfg(rapx_ge_95)]
    {
        assert_contain(&output, "HashMap\": True, <0,0,1,1>");
        assert_contain(&output, "HashSet\": True, <0,1,1>");
        assert_contain(&output, "BTreeMap\": True, <0,0,1>");
        assert_contain(&output, "BTreeSet\": True, <0,1>");
    }
    #[cfg(not(rapx_ge_95))]
    {
        assert_contain(&output, "HashMap\": True, <0,0,1>");
        assert_contain(&output, "HashSet\": True, <0,1>");
        assert_contain(&output, "BTreeMap\": True, <0,0,1>");
        assert_contain(&output, "BTreeSet\": True, <0,1>");
    }
}

#[test]
fn heapowner_nested() {
    let output = run_with_args("analyze/heapowner_nested", CMD_ANALYZE_HEAPOWNER);
    for pattern in [
        "X\": False, <1>",
        "Y\": False, <1>",
        "Example\": True, <1,1,0,1>",
    ] {
        assert_contain(&output, pattern);
    }
}

#[test]
fn heapowner_proxy() {
    let output = run_with_args("analyze/heapowner_proxy", CMD_ANALYZE_HEAPOWNER);
    for pattern in [
        "Proxy1\": False, <0>",
        "Proxy2\": True, <0>",
        "Proxy3\": False, <0,0>",
        "Proxy4\": False, <1>",
        "Proxy5\": True, <0>",
    ] {
        assert_contain(&output, pattern);
    }
}

// ===============Path Analysis Tests==============
#[test]
fn path_1() {
    let output = run_with_args("analyze/path_1", CMD_ANALYZE_PATHS);
    assert_contain(&output, "Function: \"example\":");
    assert_contain(&output, "Path [0, 3, 4, 6, 7, 9]");
    assert_contain(&output, "Path [0, 2, 4, 5, 8, 9]");
    assert_eq!(path_count_for(&output, "example"), 2);
}

#[test]
fn path_2() {
    let output = run_with_args("analyze/path_2", CMD_ANALYZE_PATHS);
    assert_contain(&output, "Function: \"read2\":");
    assert_contain(&output, "Path [0, 1, 2, 3, 10, 11]");
    assert_contain(&output, "Path [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11]");
    assert_contain(&output, "Path [0, 1, 2, 4, 5, 6, 12*]");
    assert_eq!(path_count_for(&output, "read2"), 3);
}

#[test]
fn path_3() {
    let output = run_with_args("analyze/path_3", CMD_ANALYZE_PATHS);
    assert_contain(&output, "Function: \"retry_once\":");
    assert_contain(&output, "Path [0, 1, 2, 1, 3]");
    assert_eq!(path_count_for(&output, "retry_once"), 1);
}

#[test]
fn path_4() {
    let output = run_with_args("analyze/path_4", CMD_ANALYZE_PATHS);
    assert_contain(&output, "Function: \"read1\":");
    assert_contain(&output, "Path [0, 1, 2, 6]");
    assert_contain(&output, "Path [0, 1, 3, 4, 1, 3, 5, 6]");
    assert_eq!(path_count_for(&output, "read1"), 2);
}

#[test]
fn path_5() {
    let output = run_with_args("analyze/path_5", CMD_ANALYZE_PATHS);
    assert_contain(&output, "Function: \"read2\":");
    assert_contain(&output, "Path [0, 1, 2, 3, 9]");
    assert_eq!(path_count_for(&output, "read2"), 2);
}

#[test]
fn path_6() {
    let output = run_with_args("analyze/path_6", CMD_ANALYZE_PATHS);
    assert_contain(&output, "Function: \"early_exit\":");
    assert_contain(&output, "Path [0, 1, 2]");
    assert_contain(&output, "Path [0, 1, 3, 4, 1, 2]");
    assert_eq!(path_count_for(&output, "early_exit"), 2);
}

#[test]
fn path_7() {
    let output = run_with_args("analyze/path_7", CMD_ANALYZE_PATHS);
    assert_contain(&output, "Function: \"walk\":");
    assert_contain(&output, "Path [0, 1, 2]");
    assert_contain(&output, "Path [0, 1, 3, 4, 5, 9, 1, 2]");
    assert_contain(&output, "Path [0, 1, 3, 4, 6, 7, 8, 4, 5, 9, 1, 2]");
    assert_contain(
        &output,
        "Path [0, 1, 3, 4, 6, 7, 8, 4, 5, 9, 1, 3, 4, 5, 9, 1, 2]",
    );
    assert_eq!(path_count_for(&output, "walk"), 4);
}

#[test]
fn path_false_1() {
    let output = run_with_args("analyze/path_false_1", CMD_ANALYZE_PATHS);
    assert_contain(&output, "Function: \"classify\":");
    assert_contain(&output, "Path [0, 1, 2]");
    assert_contain(&output, "Path [0, 1, 3, 4, 5, 6, 7, 10, 1, 2]");
    assert_eq!(path_count_for(&output, "classify"), 4);
}

#[test]
fn path_false_1_repeat_1() {
    let output = run_with_args("analyze/path_false_1", CMD_ANALYZE_PATHS_REPEAT_1);
    assert_eq!(path_count_for(&output, "classify"), 5);
    assert_contain(&output, "Path [0, 1, 2]");
}

#[test]
fn path_false_1_repeat_2() {
    let output = run_with_args("analyze/path_false_1", CMD_ANALYZE_PATHS_REPEAT_2);
    assert_eq!(path_count_for(&output, "classify"), 6);
    assert_contain(&output, "Path [0, 1, 2]");
}

// Path count checks for functions whose verification result changed
// after correct phantom-path pruning.

#[test]
fn init_std_unsound_08_paths() {
    let output = run_with_args("verify_units/init_std_unsound_8", CMD_ANALYZE_PATHS);
    assert_eq!(
        path_count_for(&output, "unsound_len_bound_loop_skips_even_indices"),
        1
    );
}

#[test]
fn align_unsound_05_paths() {
    let output = run_with_args("verify_units/align_unsound_5", CMD_ANALYZE_PATHS);
    assert_eq!(
        path_count_for(&output, "unsound_iteration_count_can_leave_unaligned"),
        4
    );
}

// ===============Range Analysis Tests==============

#[test]
fn range_1() {
    let output = run_with_args("analyze/range_1", CMD_ANALYZE_RANGE);

    let expected_ranges = vec![
        "_1 => Regular [0, 0]",
        "_2 => Regular [Min, Max]",
        "_4 => Regular [0, 100]",
        "_6 => Regular [0, 99]",
        "_11 => Regular [1, 99]",
        "_12 => Regular [0, 98]",
        "_34 => Regular [1, 100]",
    ];

    for expected in expected_ranges {
        assert!(
            output.contains(expected),
            "Missing expected range: '{}'\nFull output:\n{}",
            expected,
            output
        );
    }
}

#[test]
fn interprocedural_range() {
    let output = run_with_args("analyze/range_2", CMD_ANALYZE_RANGE);

    let expected_ranges = vec![
        "_1 => Regular [42, 42]",
        "_2 => Regular [Min, Max]",
        "_4 => Regular [52, 52]",
        "_5 => Regular [100, 100]",
    ];

    for expected in expected_ranges {
        assert!(
            output.contains(expected),
            "Missing expected range: '{}'\nFull output:\n{}",
            expected,
            output
        );
    }
}

#[test]
fn callgraph_dynamic_dispatch() {
    let output = run_with_args("analyze/callgraph_dynamic", CMD_ANALYZE_CALLGRAPH);

    let expected_calls = vec!["-> <Dog as Animal>::speak", "-> <Cat as Animal>::speak"];

    for expected in expected_calls {
        assert!(
            output.contains(expected),
            "Missing dynamic call '{}'\nFull output:\n{}",
            expected,
            output
        );
    }
}

#[test]
fn symbolic_interval() {
    let output = run_with_args("analyze/range_symbolic", CMD_ANALYZE_RANGE);

    let expected_ranges = vec![
        "Var: (_5.0: i32). [ Binary(AddWithOverflow, Place(_1), Constant(Val(Scalar(0x00000001), i32))) , Binary(AddWithOverflow, Place(_1), Constant(Val(Scalar(0x00000001), i32))) ]",
        "Var: _6. [ Place(_1) , Place(_1) ]",
        "Var: _8. [ Constant(Val(Scalar(0x00000001), i32)) , Constant(Val(Scalar(0x00000001), i32)) ]",
    ];

    for expected in expected_ranges {
        assert!(
            output.contains(expected),
            "Missing expected symbolic interval: '{}'\nFull output:\n{}",
            expected,
            output
        );
    }
}

#[test]
fn adg_bug_regression() {
    // This test pass if don't panic (e.g., stack overflow) during ADG construction and resolution.
    let _ = run_with_args("analyze/adg_bug_regression", CMD_ANALYZE_ADG);
}

#[test]
fn adg_module_reexport_cycle() {
    let path = project_path("analyze/adg_module_cycle").join("api_graph.yml");
    let _ = std::fs::remove_file(&path);
    let _ = run_with_args("analyze/adg_module_cycle", CMD_ANALYZE_ADG);
    let graph = std::fs::read_to_string(path)
        .expect("ADG analysis should finish despite a cyclic module re-export");
    assert_contain(&graph, "path: outer::target");
}

#[test]
fn adg_projection_unification_does_not_escape_infer_vars() {
    let path = project_path("analyze/adg_projection_unify").join("api_graph.yml");
    let _ = std::fs::remove_file(&path);
    let _ = run_with_args("analyze/adg_projection_unify", CMD_ANALYZE_ADG);
    let graph = std::fs::read_to_string(path)
        .expect("ADG analysis should handle associated types in candidate types");
    assert_contain(&graph, "as Convert>::convert");
}

#[test]
fn adg_simple_graph() {
    let stats_path = project_path("analyze/adg_simple_graph").join("adg_stats.json");
    let stats = std::fs::read_to_string(&stats_path).expect("read ADG stats fail");
    let path = project_path("analyze/adg_simple_graph").join("api_graph.yml");
    let _ = std::fs::remove_file(&path);
    let _ = run_with_watchdog("analyze/adg_simple_graph", CMD_ANALYZE_ADG);
    let graph_str = std::fs::read_to_string(&path).expect("read api_graph.yml fail");
    assert_contain(&graph_str, "path: foo");
    assert_contain(&graph_str, "path: bar");
    assert_contain(&graph_str, "path: vec_arg");
    assert_not_contain(&graph_str, "path: unstable_api");
    assert_not_contain(&graph_str, "assert_fields_are_eq");
    assert_contain(
        &graph_str,
        "path: std::vec::Vec::<i32, std::alloc::Global::<>>",
    );
    assert_contain(&graph_str, "path: Item");
    assert_contain(&graph_str, "type: api");
    assert_contain(&graph_str, "type: ty");
    assert_contain(&graph_str, "type: Ret");
    assert_contain(&graph_str, "type: Arg");
    assert_contain(&graph_str, "from: 0");
    assert_contain(&graph_str, "to: 1");
    assert_contain(&graph_str, "from: 1");
    assert_contain(&graph_str, "to: 2");
    assert_contain(
        &graph_str,
        "path: <Item::<> as std::cmp::PartialEq<Item::<>>>::eq",
    );

    let unstable_path = project_path("analyze/adg_simple_graph").join("api_graph_unstable.yml");
    let _ = std::fs::remove_file(&unstable_path);
    let _ = run_with_watchdog(
        "analyze/adg_simple_graph",
        &[
            "analyze",
            "adg",
            "--include-unstable-api",
            "--dump",
            "api_graph_unstable.yml",
        ],
    );
    let graph_str = std::fs::read_to_string(&unstable_path).expect("read unstable API graph fail");
    assert_contain(&graph_str, "path: unstable_api");
    assert_contain(&graph_str, "assert_fields_are_eq");
    assert_contain(&graph_str, "path: vec_arg");
    std::fs::remove_file(unstable_path).expect("remove unstable API graph fail");
    std::fs::write(stats_path, stats).expect("restore ADG stats fail");
}

#[test]
fn adg_json_dump_supports_generic_apis() {
    let path = project_path("analyze/mono").join("api_graph.json");
    let _ = std::fs::remove_file(&path);
    let _ = run_with_args("analyze/mono", CMD_ANALYZE_ADG_JSON);
    let json = std::fs::read_to_string(path).expect("read generic ADG JSON");
    let graph: serde_json::Value = serde_json::from_str(&json).expect("parse generic ADG JSON");
    let node = graph["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|node| node["path"] == "write_generic")
        .expect("monomorphic API node");
    assert_eq!(node["generic_args"], serde_json::json!(["u8"]));
    assert!(!json.contains("write_generic::<T>"));
}

#[test]
fn ssa_transform() {
    let output = run_with_args("analyze/ssa_transform", CMD_ANALYZE_SSA);
    assert_contain(&output, "ssa lvalue check true");
}

#[test]
fn safetyflow_safe_caller() {
    let output = run_with_args("analyze/safetyflow_safe_caller", CMD_ANALYZE_SAFETYFLOW);
    assert_contain(&output, "from_raw_parts");
}

#[test]
fn safetyflow_raw_ptr() {
    let output = run_with_args("analyze/safetyflow_raw_ptr", CMD_ANALYZE_SAFETYFLOW);
    assert_contain(&output, "*raw* ptr deref");
}

#[test]
fn safetyflow_static_mut() {
    let output = run_with_args("analyze/safetyflow_static_mut", CMD_ANALYZE_SAFETYFLOW);
    assert_contain(&output, "COUNTER");
}

#[test]
fn scan_raw_ptr_deref() {
    let output = run_with_args("analyze/safetyflow_raw_ptr", CMD_VERIFY_SCAN);
    assert_contain(&output, "[rapx::verify] function: main");
}

#[test]
fn scan_static_mut() {
    let output = run_with_args("analyze/safetyflow_static_mut", CMD_VERIFY_SCAN);
    assert_contain(&output, "[rapx::verify] function: main");
    assert_contain(&output, "Unknown");
    assert_contain(&output, "UNSOUND");
}

// ===============Contract Analysis Tests==============

/// Extract the report block for one API: from its `API: <api>:` header to the
/// next `API: ` header (or end of output). Empty string if the API is absent.
fn contract_block<'a>(output: &'a str, api: &str) -> &'a str {
    let marker = format!("API: {api}:");
    let Some(pos) = output.find(&marker) else {
        return "";
    };
    let rest = &output[pos + marker.len()..];
    match rest.find("API: ") {
        Some(end) => &rest[..end],
        None => rest,
    }
}

#[test]
fn contract_simple() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    // Both public APIs must be listed, signature view.
    // (def_path_str renders local-crate items without the crate prefix.)
    assert_contain(&output, "API: make_slice:");
    assert_contain(&output, "API: make_slice_via_helper:");
    assert_contain(&output, "NonNull(data)");
    // The intermediate private function must show up in a provenance path.
    assert_contain(&output, "slice_helper");
    let block = contract_block(&output, "make_slice_via_helper");
    assert_contain(
        block,
        "contract: Allocated(data, u8, len)  (from ValidPtr(data, T, len))",
    );
    assert_contain(
        block,
        "contract: InBound(data, u8, len)  (from ValidPtr(data, T, len))",
    );
    assert_contain(
        block,
        "from: make_slice_via_helper@bb0 -> slice_helper@bb0 -> std::slice::from_raw_parts",
    );
}

#[test]
fn contract_property_candidates() {
    let fixture = "analyze/contract_simple";
    let path = std::env::temp_dir().join(format!(
        "rapx-property-candidates-{}.json",
        std::process::id()
    ));
    std::fs::File::create_new(&path).expect("reserve property contract report");
    run_with_watchdog(
        fixture,
        &[
            "analyze",
            "contract",
            "--glob",
            "property_*",
            "--dump",
            path.to_str().unwrap(),
        ],
    );
    let json = std::fs::read_to_string(&path).expect("read property contract JSON");
    std::fs::remove_file(path).expect("remove property contract JSON");
    let report: serde_json::Value =
        serde_json::from_str(&json).expect("parse property contract JSON");
    let api = |name: &str| {
        report["apis"]
            .as_array()
            .unwrap()
            .iter()
            .find(|entry| entry["api"] == name)
            .unwrap_or_else(|| panic!("missing API {name}: {json}"))
    };
    let candidate = |name: &str, contract: &str| {
        let api = api(name);
        api["contracts"]
            .as_array()
            .unwrap()
            .iter()
            .find(|entry| entry["contract"] == contract)
            .unwrap_or_else(|| panic!("missing {contract} on {name}: {api}"))
    };
    let text = run_with_watchdog(fixture, &["analyze", "contract", "--glob", "property_*"]);
    for (name, contract, depends) in [
        (
            "property_copy",
            "NonOverlap(out, input, u32, count)",
            &["count", "input", "out"][..],
        ),
        ("property_disjoint", "NonOverlap(indices)", &["indices"]),
        ("property_typed", "Typed(src, T)", &["src"]),
        ("property_typed", "Init(src, T, 1)", &["src"]),
        (
            "property_string",
            "ValidString(data, u8, len)",
            &["data", "len"],
        ),
        ("property_cstr", "ValidCStr(bytes, len(bytes))", &["bytes"]),
        ("property_cstr_ptr", "ValidCStr(ptr, 1)", &["ptr"]),
        ("property_unwrap", "Unwrap(value, Some)", &["value"]),
        ("property_unwrap", "Unwrap(result, Err)", &["result"]),
    ] {
        assert_eq!(
            candidate(name, contract)["depends"],
            serde_json::json!(depends),
            "{contract}"
        );
        assert_contain(
            contract_block(&text, name),
            &format!("contract: {contract}"),
        );
    }
    let copy = candidate("property_copy", "NonOverlap(out, input, u32, count)");
    assert_contain(&copy["provenances"].to_string(), "copy_helper");
    let typed_api = api("property_typed");
    assert_not_contain(&typed_api["contracts"].to_string(), "zeroed");
    assert!(
        typed_api["flags"]
            .as_object()
            .unwrap()
            .values()
            .all(|flag| flag == false),
        "{typed_api}"
    );
}

fn address_api(name: &str) -> serde_json::Value {
    let dir = "analyze/contract_addresses";
    let file = format!("target/{name}-{}.json", std::process::id());
    let path = project_path(dir).join(&file);
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::File::create_new(&path).unwrap();
    run_with_watchdog(
        dir,
        &["analyze", "contract", "--glob", name, "--dump", &file],
    );
    let mut report: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    std::fs::remove_file(path).unwrap();
    assert_eq!(report["apis"][0]["api"], name, "{report}");
    report["apis"][0].take()
}

#[test]
fn contract_diamond_pairs_origins_with_paths() {
    let api = address_api("diamond");
    let block = regex::Regex::new(r"@bb[0-9]+").unwrap();
    let mut evidence = Vec::new();
    for c in api["contracts"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|c| c["contract"] == "NonNull(p)")
    {
        let mut paths: Vec<_> = c["provenances"]
            .as_array()
            .unwrap()
            .iter()
            .map(|p| block.replace_all(p.as_str().unwrap(), ""))
            .collect();
        paths.sort_unstable();
        evidence.push((c["origin"].as_str(), paths));
    }
    evidence.sort_unstable();
    let slice = "diamond -> std::slice::from_raw_parts";
    let direct = "diamond -> input_read -> std::ptr::read";
    let via = "diamond -> via -> input_read -> std::ptr::read";
    assert_eq!(
        serde_json::json!(evidence),
        serde_json::json!([
            [null, [slice]],
            ["ValidPtr(data, T, len)", [slice]],
            ["ValidPtr(src, T, 1)", [direct, via]]
        ])
    );
}

#[test]
fn contract_hidden_dependencies_merge_only_matching_reports() {
    let api = address_api("hidden_lengths");
    assert_eq!(api["flags"]["partial_contract"], true);
    let init: Vec<_> = api["contracts"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|c| c["contract"].as_str().unwrap().starts_with("Init("))
        .map(|c| (&c["contract"], &c["depends"], &c["partial"]))
        .collect();
    assert_eq!(
        serde_json::json!(init),
        serde_json::json!([
            ["Init(p, u8, ?)", ["a", "b", "p"], true],
            ["Init(q, u8, ?)", ["c", "q"], true]
        ])
    );
}

#[test]
fn contract_stack_slots_are_not_external_addresses() {
    for name in ["take_local", "take_copy"] {
        let api = address_api(name);
        assert!(api["contracts"].as_array().unwrap().is_empty(), "{api}");
        assert_eq!(api["flags"]["unresolved_local"], true, "{api}");
    }

    let api = address_api("copied_pointer");
    let contracts = api["contracts"].as_array().unwrap();
    assert_eq!(contracts.len(), 6, "{api}");
    for contract in contracts {
        assert_eq!(contract["depends"], serde_json::json!(["y"]));
        assert_eq!(contract["provenances"].as_array().unwrap().len(), 2);
    }
}

#[test]
fn contract_stack_slot_pointer_keeps_independent_length() {
    let api = address_api("local_with_length");
    assert_eq!(api["flags"]["unresolved_local"], true);
    assert_eq!(api["flags"]["partial_contract"], true);
    let contracts: Vec<_> = api["contracts"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| (&c["contract"], &c["depends"], &c["partial"]))
        .collect();
    assert_eq!(
        serde_json::json!(contracts),
        serde_json::json!([
            ["Allocated(?, u8, n)", ["n"], true],
            ["InBound(?, u8, n)", ["n"], true],
            ["Init(?, u8, n)", ["n"], true],
            [
                "ValidNum(size_of(u8) Mul n Le 9223372036854775807)",
                ["n"],
                false
            ]
        ])
    );
}

fn address_contracts(api: &serde_json::Value) -> Vec<&str> {
    api["contracts"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| c["contract"].as_str().unwrap())
        .collect()
}

#[test]
fn contract_direct_field_write_preserves_address_conditions() {
    let api = address_api("write_field");
    assert_eq!(
        address_contracts(&api),
        [
            "Align(&raw const *(p).0, u8)",
            "Allocated(&raw const *(p).0, u8, 1)",
            "InBound(&raw const *(p).0, u8, 1)",
            "NonNull(&raw const *(p).0)",
        ]
    );
    assert!(
        api["flags"]
            .as_object()
            .unwrap()
            .values()
            .all(|f| f == false),
        "{api}"
    );

    // An independent pointer still requires all of its old contents.
    let alias = address_api("maybe_alias");
    assert_eq!(
        address_contracts(&alias),
        [
            "Align(p, u8)",
            "Allocated(p, u8, 1)",
            "InBound(p, u8, 1)",
            "Init(p, u8, 1)",
            "NonNull(p)",
            "Typed(p, u8)",
        ]
    );
}

#[test]
fn contract_static_read_write_keep_zero_input_conditions() {
    // Before P5b2 static_read had only incompleteness flags and no contracts.
    let read = address_api("static_read");
    assert_eq!(
        address_contracts(&read),
        [
            "Align(SLOT, u32)",
            "Allocated(SLOT, u32, 1)",
            "InBound(SLOT, u32, 1)",
            "Init(SLOT, u32, 1)",
            "NonNull(SLOT)",
            "Typed(SLOT, u32)",
        ]
    );
    assert!(
        read["flags"]
            .as_object()
            .unwrap()
            .values()
            .all(|f| f == false)
    );
    assert!(
        read["contracts"]
            .as_array()
            .unwrap()
            .iter()
            .all(|c| c["depends"] == serde_json::json!([]))
    );

    let write = address_api("static_write");
    assert_eq!(
        address_contracts(&write),
        [
            "Align(SLOT, u32)",
            "Allocated(SLOT, u32, 1)",
            "InBound(SLOT, u32, 1)",
            "NonNull(SLOT)",
        ]
    );
    assert!(
        write["flags"]
            .as_object()
            .unwrap()
            .values()
            .all(|f| f == false)
    );
    assert!(!write["contracts"].to_string().contains("Init("));
}

#[test]
fn contract_fixed_addresses_keep_identity_offset_and_number() {
    // Before P5b2 these range contracts all used `?` for the pointer;
    // fixed_number had no contracts. The two static forms must remain distinct.
    let prefix = address_api("fixed_prefix");
    assert_eq!(
        address_contracts(&prefix),
        [
            "Allocated(BUF, u8, n)",
            "InBound(BUF, u8, n)",
            "Init(BUF, u8, n)",
            "ValidNum(size_of(u8) Mul n Le 9223372036854775807)",
        ]
    );
    assert!(
        prefix["contracts"]
            .as_array()
            .unwrap()
            .iter()
            .all(|c| c["depends"] == serde_json::json!(["n"]))
    );

    let offset = address_api("static_offset");
    assert_eq!(
        address_contracts(&offset),
        [
            "Align(BUF + 1 bytes, u8)",
            "Allocated(BUF + 1 bytes, u8, n)",
            "InBound(BUF + 1 bytes, u8, n)",
            "Init(BUF + 1 bytes, u8, n)",
            "NonNull(BUF + 1 bytes)",
            "NonNull(BUF + 1 bytes)",
            "ValidNum(size_of(u8) Mul n Le 9223372036854775807)",
        ]
    );
    for kind in ["Allocated", "InBound", "Init"] {
        let contract = offset["contracts"]
            .as_array()
            .unwrap()
            .iter()
            .find(|c| c["contract"].as_str().unwrap().starts_with(kind))
            .unwrap();
        assert_eq!(contract["depends"], serde_json::json!(["n"]));
    }

    let number = address_api("fixed_number");
    assert_eq!(
        address_contracts(&number),
        [
            "Align((4096 as *const u32), u32)",
            "Allocated((4096 as *const u32), u32, 1)",
            "InBound((4096 as *const u32), u32, 1)",
            "Init((4096 as *const u32), u32, 1)",
            "NonNull((4096 as *const u32))",
            "Typed((4096 as *const u32), u32)",
        ]
    );
    assert!(
        number["flags"]
            .as_object()
            .unwrap()
            .values()
            .all(|f| f == false)
    );
    for api in [prefix, offset, number] {
        assert!(!api.to_string().contains("AllocId"));
        assert!(!api.to_string().contains("DefId"));
        assert!(!api.to_string().contains("Init(?"));
    }
}

#[test]
fn contract_wide_static_offset_is_an_unambiguous_byte_offset() {
    let api = address_api("wide_read");
    assert_eq!(
        address_contracts(&api),
        [
            "Align(WIDE + 2 bytes, u16)",
            "Allocated(WIDE + 2 bytes, u16, 1)",
            "InBound(WIDE + 2 bytes, u16, 1)",
            "Init(WIDE + 2 bytes, u16, 1)",
            "NonNull(WIDE + 2 bytes)",
            "Typed(WIDE + 2 bytes, u16)",
        ]
    );
    assert!(!api.to_string().contains("WIDE[2]"));
}

#[test]
fn contract_direct_statics_and_plain_numbers_add_no_contracts() {
    for name in ["direct_*", "plain_number"] {
        let output = run_with_watchdog(
            "analyze/contract_addresses",
            &["analyze", "contract", "--glob", name],
        );
        assert_not_contain(&output, "contract:");
    }
}

#[test]
fn contract_glob_filter() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT_GLOB);
    assert_contain(&output, "make_slice_via_helper");
    // The non-matching API must be filtered out entirely.
    assert_not_contain(&output, "API: make_slice:");
}

#[test]
fn contract_mono_groups_instances_under_generic_api() {
    let output = run_with_args("analyze/mono", CMD_ANALYZE_CONTRACT_MONO);
    let block = contract_block(&output, "read_generic");
    assert_contain(block, "Mono: read_generic::<u8>:");
    assert_contain(block, "contract:");
    assert_not_contain(block, "Mono: read_generic::<T>:");
}

#[test]
fn contract_mono_dump_nests_results_under_generic_api() {
    let path = project_path("analyze/mono").join("api_contracts.json");
    let _ = std::fs::remove_file(&path);
    let _ = run_with_args("analyze/mono", CMD_ANALYZE_CONTRACT_MONO_DUMP);
    let json = std::fs::read_to_string(path).expect("read mono contract JSON");
    let report: serde_json::Value = serde_json::from_str(&json).expect("parse mono contract JSON");
    let api = report["apis"]
        .as_array()
        .unwrap()
        .iter()
        .find(|entry| entry["api"] == "read_generic")
        .expect("generic API entry");
    let monos = api["monos"].as_array().expect("mono API array");
    let mono = monos
        .iter()
        .find(|entry| entry["api"] == "read_generic::<u8>")
        .expect("u8 mono API entry");
    assert!(!mono["contracts"].as_array().unwrap().is_empty());
}

#[test]
fn contract_mono_uses_pruned_graph() {
    let path = project_path("analyze/mono_pruned").join("api_contracts.json");
    let _ = std::fs::remove_file(&path);
    let _ = run_with_args("analyze/mono_pruned", CMD_ANALYZE_CONTRACT_MONO_DUMP);
    let json = std::fs::read_to_string(path).expect("read pruned mono contract JSON");
    let report: serde_json::Value = serde_json::from_str(&json).expect("parse mono contract JSON");
    let api = report["apis"]
        .as_array()
        .unwrap()
        .iter()
        .find(|entry| entry["api"] == "read_generic")
        .expect("generic API entry");
    let monos = api["monos"].as_array().expect("mono API array");
    assert!(
        !monos.is_empty() && monos.len() < 204,
        "contract --mono should discard instances from the unpruned graph"
    );
}

#[test]
fn mono_analysis_does_not_write_adg_stats() {
    let path = project_path("analyze/mono").join("adg_stats.json");
    let _ = std::fs::remove_file(&path);
    let _ = run_with_args("analyze/mono", CMD_ANALYZE_CONTRACT_MONO);
    assert!(
        !path.exists(),
        "mono contract analysis must not overwrite adg_stats.json"
    );
}

#[test]
fn contract_dump_json() {
    // Delete first: a crashed analyzer must not leave the committed artifact
    // behind to satisfy these assertions.
    let _ =
        std::fs::remove_file(project_path("analyze/contract_simple").join("api_contracts.json"));
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT_DUMP);
    // With --dump, the contract report goes to the JSON file only,
    // not to stdout.
    assert_not_contain(&output, "API Contracts Report");
    assert_not_contain(&output, "ValidPtr");
    let json =
        std::fs::read_to_string(project_path("analyze/contract_simple").join("api_contracts.json"))
            .expect("read api_contracts.json fail");
    assert_contain(&json, "make_slice");
    assert_contain(&json, "from_raw_parts");
    assert_contain(&json, "ValidPtr");
    assert_contain(&json, "contract");
    assert_contain(&json, "provenances");
    let block = json_api_block(&json, "make_slice_via_helper");
    // Every supported atom in ValidPtr is a candidate, including both atoms
    // nested in its disjunction. The outer compound supplies their origin.
    let report: serde_json::Value = serde_json::from_str(&json).expect("parse contract JSON");
    let api = report["apis"]
        .as_array()
        .unwrap()
        .iter()
        .find(|entry| entry["api"] == "make_slice_via_helper")
        .expect("make_slice_via_helper API entry");
    let mut valid_ptr_contracts: Vec<&str> = api["contracts"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|entry| entry["origin"] == "ValidPtr(data, T, len)")
        .map(|entry| entry["contract"].as_str().unwrap())
        .collect();
    valid_ptr_contracts.sort_unstable();
    assert_eq!(
        valid_ptr_contracts,
        [
            "Allocated(data, u8, len)",
            "InBound(data, u8, len)",
            "NonNull(data)"
        ],
        "unexpected ValidPtr candidates:\n{json}"
    );
    assert_not_contain(block, "Size(");
}

#[test]
fn contract_dump_json_depends() {
    let _ =
        std::fs::remove_file(project_path("analyze/contract_simple").join("api_contracts.json"));
    let _ = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT_DUMP);
    let json =
        std::fs::read_to_string(project_path("analyze/contract_simple").join("api_contracts.json"))
            .expect("read api_contracts.json fail");
    let report: serde_json::Value = serde_json::from_str(&json).expect("parse contract JSON");
    let depends = |api: &str, contract: &str| {
        let api = report["apis"]
            .as_array()
            .unwrap()
            .iter()
            .find(|entry| entry["api"] == api)
            .unwrap_or_else(|| panic!("missing API {api}: {json}"));
        let contract = api["contracts"]
            .as_array()
            .unwrap()
            .iter()
            .find(|entry| entry["contract"] == contract)
            .unwrap_or_else(|| panic!("missing contract {contract} on {api}: {json}"));
        let mut depends: Vec<String> = contract["depends"]
            .as_array()
            .expect("depends must be an array")
            .iter()
            .map(|place| place.as_str().unwrap().to_string())
            .collect();
        depends.sort();
        depends
    };

    assert_eq!(
        depends("make_slice", "Init(data, u8, len)"),
        ["data", "len"]
    );
    assert_eq!(depends("use_id_pair", "NonNull(s.a)"), ["s.a"]);
    assert_eq!(
        depends("internalized_after_field_write", "Init(?, u8, len)"),
        ["*(p).a", "len"]
    );
    assert_eq!(
        depends("internalized_after_int_arith", "Init(?, u8, len)"),
        ["len", "q"]
    );
    assert_eq!(depends("use_offset_ptr", "Init(?, u8, len)"), ["len", "q"]);
    assert_eq!(
        depends("use_precise_then_unknown", "Init(?, u8, len)"),
        ["len", "q"]
    );
    assert_eq!(
        depends("use_unknown_then_unknown", "Init(?, u8, len)"),
        ["len", "q"]
    );
    assert_eq!(
        depends("use_indexed_len", "Init(p, u8, ?)"),
        ["*(data)", "idx", "p"]
    );
    assert_eq!(depends("use_partial_parent", "Init(p, u8, ?)"), ["p", "s"]);
    assert_eq!(
        depends("use_deep_projection", "Init(p, u8, ?)"),
        ["*(d).next.next.next.next", "p"]
    );
    assert_eq!(
        depends("use_indexed_actual", "Init(p, u8, ?)"),
        ["*(data)", "idx", "p"]
    );
    assert_eq!(
        depends("use_deep_actual", "Init(p, u8, ?)"),
        ["d.next.next.next.next", "p"]
    );
    assert_eq!(
        depends("use_matrix_len", "Init(p, u8, ?)"),
        ["*(data)", "i", "j", "p"]
    );
    assert_eq!(
        depends("use_matrix_actual", "Init(p, u8, ?)"),
        ["*(data)", "i", "j", "p"]
    );
}

#[test]
fn contract_copy_chain_reduction() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    assert_contain(&output, "API: write_via_copy:");
    let block = contract_block(&output, "write_via_copy");
    // The contract must reduce through `let q = p` back to the parameter `p`,
    // not a MIR temporary (out-of-signature locals render as `argN`).
    assert_contain(block, "Align(p, u8)");
    assert_not_contain(block, "(arg");
}

#[test]
fn contract_const_argument() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    assert_contain(&output, "API: slice_const_len:");
    let block = contract_block(&output, "slice_const_len");
    // The constant length 8 must survive into the rendered contract.
    assert_contain(block, "Init(data, u8, 8)");
}

#[test]
fn contract_recursion_terminates() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    assert_contain(&output, "API: rec_slice:");
    let block = contract_block(&output, "rec_slice");
    assert_contain(block, "NonNull(data)");
    // Kleene iteration over the recursive cycle must terminate and flag the
    // result as obtained via recursion.
    assert_contain(block, "recursion: true");
}

#[test]
fn contract_generic_api() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    assert_contain(&output, "API: read_generic:");
    let block = contract_block(&output, "read_generic");
    // Type parameter appears generically (identity substs at the entry).
    assert_contain(block, "Align(p, T)");
    assert_contain(block, "Init(p, T, 1)");
}

#[test]
fn contract_call_destination_overwrite() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    // `p = identity_ptr(p)` overwrites the parameter: the ptr::write contracts
    // constrain the post-call value, but mutation's return relation transfers
    // them back through the call onto the entry parameter.
    assert_contain(&output, "API: overwrite_param:");
    let block = contract_block(&output, "overwrite_param");
    assert_contain(block, "Align(p, u8)");
    assert_contain(block, "NonNull(p)");
    assert_not_contain(block, "unsupported_assign: true");
}

#[test]
fn contract_partial_write() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    // The direct field write satisfies no old-content precondition, but the
    // field's address, allocation and range still have to be valid.
    let block = contract_block(&output, "partial_write");
    for contract in [
        "Align(&raw mut *(p).a, u8)",
        "Allocated(&raw mut *(p).a, u8, 1)",
        "InBound(&raw mut *(p).a, u8, 1)",
        "NonNull(&raw mut *(p).a)",
    ] {
        assert_contain(block, contract);
    }
    assert_not_contain(block, "Init(");
    assert_not_contain(block, "unsupported_assign: true");
    assert_not_contain(block, "partial_contract: true");
    assert_not_contain(block, "incomplete:");
}

#[test]
fn contract_dump_json_flags() {
    let _ =
        std::fs::remove_file(project_path("analyze/contract_simple").join("api_contracts.json"));
    let _ = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT_DUMP);
    let json =
        std::fs::read_to_string(project_path("analyze/contract_simple").join("api_contracts.json"))
            .expect("read api_contracts.json fail");
    // Every API record carries its incompleteness flags, including APIs whose
    // contracts were all killed (they are reported for the flags alone).
    assert_contain(&json, "\"flags\"");
    let block = json_api_block(&json, "overwrite_param");
    assert_contain(block, "\"partial\": false");
    assert_not_contain(block, "\"unsupported_assign\": true");
    assert_contain(&json, "\"recursion\": true");
}

#[test]
fn contract_call_penetration_nonnull() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    assert_contain(&output, "API: bar_nonnull:");
    let block = contract_block(&output, "bar_nonnull");
    // Contracts must penetrate `NonNull::as_ptr` onto the parameter itself
    // (as_ptr is a Transmute-shaped forwarder, so the whole param), with the
    // constant length preserved; no kill flag may be set.
    assert_not_contain(block, "NonNull(ptr)");
    assert_contain(block, "Align(ptr, i32)");
    assert_contain(block, "Init(ptr, i32, 3)");
    assert_contain(block, "unresolved_local: true");
    assert_not_contain(block, "unsupported_assign: true");
}

#[test]
fn contract_sanitize_nonnull_final_direct() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    assert_contain(&output, "API: bar_nonnull_forwarded:");
    let block = contract_block(&output, "bar_nonnull_forwarded");
    // The root calls only the local forwarder: return transfer produces the
    // final NonNull-typed `ptr` place, so R4 cannot remove this contract.
    assert_not_contain(block, "NonNull(ptr)");
    assert_contain(block, "Align(ptr, i32)");
    assert_contain(block, "Init(ptr, i32, 3)");
    assert_contain(block, "unresolved_local: true");
    assert_not_contain(block, "unsupported_assign: true");
}

#[test]
fn contract_call_penetration_vec() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    assert_contain(&output, "API: bar_vec:");
    let block = contract_block(&output, "bar_vec");
    // Both `Vec::as_ptr` and `Vec::len` penetrate: the pointer contracts land
    // on the deep buffer field chain, ValidNum on the len field.
    assert_not_contain(block, "NonNull(*(v).buf.inner.ptr.pointer)");
    assert_contain(block, "Align(*(v).buf.inner.ptr.pointer, i32)");
    assert_contain(block, "Init(*(v).buf.inner.ptr.pointer, i32, *(v).len)");
    assert_contain(
        block,
        "ValidNum(size_of(i32) Mul *(v).len Le 9223372036854775807)",
    );
    assert_not_contain(block, "incomplete");
    assert_not_contain(block, "(arg");
}

#[test]
fn contract_sanitize_local_nonnull_name_kept() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "local_nonnull");
    assert_contain(block, "NonNull(");
}

#[test]
fn contract_nested_generic_env() {
    // Recursing into `Iterator::for_each` instantiates its `Self` with
    // `<T as IntoIterator>::IntoIter` — an alias over the ROOT function's
    // type parameter. Normalizing it in the nested callee's own param env
    // (where `T` is unbound) used to ICE with "Failed to normalize".
    let output = run_with_args("analyze/contract_nested_env", CMD_ANALYZE_CONTRACT);
    assert_contain(&output, "API: consume_and_write:");
    let block = contract_block(&output, "consume_and_write");
    assert_contain(block, "Align(p, u8)");
    assert_contain(block, "NonNull(p)");
    // The fixture denies `missing_debug_implementations`: RAPx's injected
    // synthetic items (SSAstmt/ESSAstmt) must carry an allow attribute, not
    // trip the user crate's lint level.
    assert_not_contain(&output, "error:");
}

#[test]
fn contract_sanitize_disable_flag() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT_NO_SANITIZE);
    let block = contract_block(&output, "ref_cast_slice");
    // With --disable-sanitize the reference-derived contracts must survive.
    assert_contain(block, "NonNull(r)");
    assert_contain(block, "Align(r, u8)");

    let path = project_path("analyze/contract_simple").join("api_contracts_raw_stats.json");
    let _ = std::fs::remove_file(&path);
    let _ = run_with_args(
        "analyze/contract_simple",
        CMD_ANALYZE_CONTRACT_NO_SANITIZE_STATS_DUMP,
    );
    let json = std::fs::read_to_string(path).expect("read api_contracts_raw_stats.json fail");
    let report: serde_json::Value = serde_json::from_str(&json).expect("parse contract JSON");
    assert_eq!(report["stats"]["num_sanitize"], 0, "stats: {json}");
    assert_eq!(report["options"]["sanitize"], false, "options: {json}");
}

#[test]
fn contract_dump_stats() {
    let path = project_path("analyze/contract_simple").join("api_contracts_stats.json");
    let _ = std::fs::remove_file(&path);
    let _ = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT_STATS_DUMP);
    let json = std::fs::read_to_string(path).expect("read api_contracts_stats.json fail");
    let report: serde_json::Value = serde_json::from_str(&json).expect("parse contract JSON");
    let num_contract = report["stats"]["num_contract"]
        .as_u64()
        .expect("stats.num_contract");
    let num_sanitize = report["stats"]["num_sanitize"]
        .as_u64()
        .expect("stats.num_sanitize");
    let reported: u64 = report["apis"]
        .as_array()
        .unwrap()
        .iter()
        .map(|api| api["contracts"].as_array().unwrap().len() as u64)
        .sum();
    assert!(num_sanitize > 0, "fixture must exercise sanitize: {json}");
    assert_eq!(
        num_contract, reported,
        "num_contract must match dump: {json}"
    );
    assert_eq!(report["options"]["sanitize"], true, "options: {json}");
    assert_eq!(report["options"]["mono"], false, "options: {json}");
}

#[test]
fn contract_sanitize_reference_cast() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    for api in ["ref_cast_slice", "ref_mut_cast_slice"] {
        let block = contract_block(&output, api);
        // The const-only `ValidNum(size_of(u8) * 1 <= MAX)` is discharged at
        // extraction (same as `slice_const_len`), so the block keeps only the
        // flag that drop leaves behind; every reference-guaranteed contract
        // must be gone.
        assert_contain(block, "unresolved_local: true");
        assert_not_contain(block, "NonNull(r)");
        assert_not_contain(block, "Align(r, u8)");
        assert_not_contain(block, "Init(r, u8, 1)");
    }
}

#[test]
fn contract_sanitize_reference_raw_and_field() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    for api in ["ref_raw_slice", "ref_field_slice"] {
        let block = contract_block(&output, api);
        assert_contain(block, "unresolved_local: true");
        assert_not_contain(block, "NonNull(");
        assert_not_contain(block, "Align(");
        assert_not_contain(block, "Init(");
    }
}

#[test]
fn contract_sanitize_reference_keeps_unproved() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);

    let block = contract_block(&output, "ref_cast_len_two");
    assert_not_contain(block, "NonNull(r)");
    assert_not_contain(block, "Align(r, u8)");
    assert_contain(block, "Init(r, u8, 2)");

    let block = contract_block(&output, "ref_align_mismatch");
    assert_not_contain(block, "NonNull(r)");
    assert_contain(block, "Align(r, AlignedZst)");

    let block = contract_block(&output, "packed_field_addr");
    assert_contain(block, "NonNull(");
    assert_contain(block, "Align(");
}

#[test]
fn contract_packed_reference_field_address() {
    for args in [CMD_ANALYZE_CONTRACT, CMD_ANALYZE_CONTRACT_NO_SANITIZE] {
        let output = run_with_watchdog("analyze/contract_simple", args);
        let block = contract_block(&output, "packed_ref_field_addr");
        assert_contain(block, "Align(&raw const *(s).f,");
        assert_not_contain(block, "Align(*(s).f,");
    }
}

#[test]
fn contract_sanitize_nested_generic() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    assert_contain(&output, "API: ref_cast_slice:");
    let remaining: Vec<_> = contract_block(&output, "ref_nested_generic")
        .lines()
        .filter_map(|line| line.trim().strip_prefix("contract: "))
        .collect();
    assert_eq!(remaining, ["Typed(r, u8)"]);
}

#[test]
fn contract_sanitize_array_reference() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);

    let block = contract_block(&output, "array_ref_slice");
    // The const-only `ValidNum(size_of(u8) * 2 <= MAX)` is discharged at
    // extraction (same as Task 1's `ref_cast_slice`), leaving only the flag.
    assert_contain(block, "unresolved_local: true");
    assert_not_contain(block, "NonNull(a)");
    assert_not_contain(block, "Align(a, u8)");
    assert_not_contain(block, "Init(a, u8, 2)");

    let block = contract_block(&output, "array_ref_too_long");
    assert_not_contain(block, "NonNull(a)");
    assert_not_contain(block, "Align(a, u8)");
    assert_contain(block, "Init(a, u8, 4)");
}

#[test]
fn contract_sanitize_slice_reference() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);

    let block = contract_block(&output, "slice_ref_exact");
    assert_contain(block, "ValidNum");
    assert_not_contain(block, "NonNull(");
    assert_not_contain(block, "Align(");
    assert_not_contain(block, "Init(");

    for api in ["slice_ref_too_long", "slice_ref_one"] {
        let block = contract_block(&output, api);
        assert_not_contain(block, "NonNull(");
        assert_not_contain(block, "Align(");
        assert_contain(block, "Init(");
    }
}

#[test]
fn contract_sanitize_slice_len_transfer() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);

    // Non-R3 flow: the length expression reduces to `len(s)`, while the raw
    // pointer parameter's own contracts are NOT reference-guaranteed.
    let block = contract_block(&output, "slice_len_raw_ptr");
    assert_contain(block, "NonNull(p)");
    assert_contain(block, "Align(p, u8)");
    assert_contain(block, "Init(p, u8, len(s))");
    assert_contain(block, "ValidNum(size_of(u8) Mul len(s) Le");

    // Dependency-only flow: the opaque length degrades to `?`, but the
    // contract itself survives the `slice::len` reduction (the JSON test
    // below pins its dependency set).
    let block = contract_block(&output, "slice_len_depend");
    assert_contain(block, "NonNull(p)");
    assert_contain(block, "Align(p, u8)");
    assert_contain(block, "Init(p, u8, ?)");
}

#[test]
fn contract_sanitize_slice_len_depend_json() {
    let path = project_path("analyze/contract_simple").join("api_contracts.json");
    let _ = std::fs::remove_file(&path);
    let _ = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT_DUMP);
    let json = std::fs::read_to_string(path).expect("read api_contracts.json fail");
    let report: serde_json::Value = serde_json::from_str(&json).expect("parse contract JSON");
    let depends = |api: &str, contract: &str| {
        let api = report["apis"]
            .as_array()
            .unwrap()
            .iter()
            .find(|entry| entry["api"] == api)
            .unwrap_or_else(|| panic!("missing API {api}: {json}"));
        let contract = api["contracts"]
            .as_array()
            .unwrap()
            .iter()
            .find(|entry| entry["contract"] == contract)
            .unwrap_or_else(|| panic!("missing contract {contract} on {api}: {json}"));
        let mut depends: Vec<String> = contract["depends"]
            .as_array()
            .expect("depends must be an array")
            .iter()
            .map(|place| place.as_str().unwrap().to_string())
            .collect();
        depends.sort();
        depends
    };
    // The opaque length's dependency must reduce onto the slice `s`, never
    // vanish with the overwritten length temp.
    assert_eq!(depends("slice_len_depend", "Init(p, u8, ?)"), ["p", "s"]);
    // The non-R3 length reduction keeps both the pointer and the slice.
    assert_eq!(
        depends("slice_len_raw_ptr", "Init(p, u8, len(s))"),
        ["p", "s"]
    );
}

#[test]
fn contract_nested_mutation_env() {
    // Mutation analysis itself recurses: inner3 -> inner4 -> leaf2, with
    // `<I as Iterator>::Item` in the nested callee args. Deriving the nested
    // callee's own typing env ICEs ("Failed to normalize").
    let output = run_with_args("analyze/contract_nested_env", CMD_ANALYZE_CONTRACT);
    assert_contain(&output, "API: root2:");
    let block = contract_block(&output, "root2");
    assert_contain(block, "NonNull(p)");
    assert_not_contain(&output, "Failed to normalize");
    assert_not_contain(&output, "error:");
}

#[test]
fn contract_permuted_type_arguments() {
    let output = run_with_watchdog("analyze/contract_nested_env", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "permuted_type_args");
    assert_contain(block, "Align(p, B)");
    assert_not_contain(block, "Align(p, A)");
}

#[test]
fn contract_preserves_expression_and_argument_identity() {
    let output = run_with_watchdog("analyze/contract_nested_env", CMD_ANALYZE_CONTRACT);
    let grouped = contract_block(&output, "grouped_length");
    assert_contain(grouped, "Init(p, u8, (n Add a) Mul b)");
    assert_contain(grouped, "Init(p, u8, n Add (a Mul b))");
    let args = contract_block(&output, "destructured");
    assert_contain(args, "NonNull(arg0.0)");
    assert_contain(args, "NonNull(arg1.0)");
}

#[test]
fn contract_generic_element_alignment_and_range() {
    let output = run_with_watchdog("analyze/contract_nested_env", CMD_ANALYZE_CONTRACT);
    let array = contract_block(&output, "array_element");
    assert_contain(array, "Init(a, T, 1)");
    assert_not_contain(array, "Align(");
    let slice = contract_block(&output, "nested_slice");
    assert_contain(slice, "size_of(u16) Mul len(s.0)");
    assert_not_contain(slice, "Init(");
    let raw = run_with_watchdog(
        "analyze/contract_nested_env",
        CMD_ANALYZE_CONTRACT_NO_SANITIZE,
    );
    assert_contain(contract_block(&raw, "array_element"), "Align(a, T)");
    assert_contain(
        contract_block(&raw, "nested_slice"),
        "Init(s.0, u16, len(s.0))",
    );
}

#[test]
fn contract_deep_projection_preserves_partial_and_dependencies() {
    let dir = "analyze/contract_nested_env";
    let path = project_path(dir).join("target/deep.json");
    let _ = std::fs::remove_file(&path);
    run_with_watchdog(dir, &["analyze", "contract", "--dump", "target/deep.json"]);
    let report: serde_json::Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    let api = report["apis"]
        .as_array()
        .unwrap()
        .iter()
        .find(|a| a["api"] == "deep_actual")
        .unwrap();
    let init = api["contracts"]
        .as_array()
        .unwrap()
        .iter()
        .find(|c| c["contract"] == "Init(p, u8, ?)")
        .unwrap_or_else(|| panic!("{api}"));
    assert_eq!(api["flags"]["partial_contract"], true);
    assert_eq!(init["partial"], true);
    assert_eq!(
        init["depends"],
        serde_json::json!(["p", "s.next.next.next.next"])
    );
    assert_eq!(init["provenances"].as_array().unwrap().len(), 1);
}

#[test]
fn contract_cache_separates_root_typing_environments() {
    let output = run_with_watchdog("analyze/contract_nested_env", CMD_ANALYZE_CONTRACT);
    for (api, expected, other) in [
        ("projection_u16", "u16", "u32"),
        ("projection_u32", "u32", "u16"),
    ] {
        let block = contract_block(&output, api);
        assert_contain(block, &format!("Align(p, {expected})"));
        assert_not_contain(block, &format!("Align(p, {other})"));
    }
}

#[test]
fn contract_trait_dispatch_resolves_contract_and_return() {
    let output = run_with_watchdog("analyze/contract_nested_env", CMD_ANALYZE_CONTRACT);
    let concrete = contract_block(&output, "concrete_dispatch");
    assert_contain(concrete, "Align(p, u16)");
    assert_contain(concrete, "Align(q, u16)");
    assert_not_contain(concrete, "indirect_call: true");
    assert_not_contain(concrete, "unknown_return: true");

    let unresolved = contract_block(&output, "unresolved_dispatch");
    assert_contain(unresolved, "indirect_call: true");
    assert_not_contain(unresolved, "  contract: ");
}

#[test]
fn contract_mutual_recursion_terminates() {
    // `a <-> b` mutual recursion. The Kleene convergence comparison used to be
    // asymmetric (the cached value carried the informational `recursion` flag,
    // the fresh value did not), so while `b` iterated, `a`'s cache entry stayed
    // at the bare placeholder and `b`'s loop never converged — the analysis
    // hung. Direct recursion (`rec_slice`) never caught this because the callee
    // reads its own already-flagged entry.
    let output = run_with_watchdog("analyze/contract_recursion", CMD_ANALYZE_CONTRACT);
    assert_contain(&output, "API: a:");
    assert_contain(&output, "API: b:");
    let block = contract_block(&output, "a");
    assert_contain(block, "NonNull(p)");
    assert_contain(block, "recursion: true");
    assert_contain(block, "std::ptr::write");
}

#[test]
fn contract_mutual_recursion_matches_single_query() {
    fn semantics(block: &str) -> std::collections::BTreeSet<&str> {
        block
            .lines()
            .filter(|line| line.starts_with("  contract: ") || line.starts_with("  incomplete: "))
            .collect()
    }

    let fixture = "analyze/contract_recursion";
    let full = run_with_watchdog(fixture, CMD_ANALYZE_CONTRACT);
    for api in ["a", "b"] {
        let single = run_with_watchdog(fixture, &["analyze", "contract", "--glob", api]);
        let block = contract_block(&full, api);
        assert_contain(block, "Align(p, u8)");
        assert_contain(block, "Align(q, u16)");
        assert_contain(block, "recursion: true");
        assert_eq!(
            semantics(block),
            semantics(contract_block(&single, api)),
            "{api}"
        );
    }
}

#[test]
fn contract_loop_expression_growth_is_bounded() {
    let output = run_with_watchdog(
        "analyze/contract_recursion",
        &["analyze", "contract", "--glob", "loop_length"],
    );
    let block = contract_block(&output, "loop_length");
    assert_contain(block, "NonNull(p)");
    assert_contain(block, "Init(p, u8, len)");
    assert_contain(block, "Init(p, u8, ?)");
    assert_contain(block, "(partial)");
    assert_contain(block, "partial_contract: true");
}

#[test]
fn contract_depth_cutoff_does_not_poison_shallow_query() {
    let fixture = "analyze/contract_recursion";
    let full = run_with_watchdog(fixture, CMD_ANALYZE_CONTRACT);
    let deep = contract_block(&full, "a_depth_cutoff");
    assert_contain(deep, "incomplete:");
    assert_not_contain(deep, "NonNull(p)");

    let shallow = contract_block(&full, "z_depth_shallow");
    assert_contain(shallow, "NonNull(p)");
    assert_not_contain(shallow, "incomplete:");
}

#[test]
fn contract_internalized_partial_write_keeps_len() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "internalized_after_field_write");
    assert_contain(block, "Init(?, u8, len)");
    assert_contain(block, "(partial)");
    assert_contain(block, "partial_contract: true");
    assert_contain(block, "unsupported_assign: true");
    assert_not_contain(block, "NonNull(?");
}

#[test]
fn contract_internalized_unsupported_rvalue_keeps_len() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "internalized_after_int_arith");
    assert_contain(block, "Init(?, u8, len)");
    assert_contain(block, "(partial)");
    assert_contain(block, "partial_contract: true");
    assert_contain(block, "unsupported_assign: true");
}

#[test]
fn contract_dump_json_partial_marker() {
    let _ =
        std::fs::remove_file(project_path("analyze/contract_simple").join("api_contracts.json"));
    let _ = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT_DUMP);
    let json =
        std::fs::read_to_string(project_path("analyze/contract_simple").join("api_contracts.json"))
            .expect("read api_contracts.json fail");
    assert_contain(&json, "\"partial\": true");
    assert_contain(&json, "\"partial_contract\": true");
}

#[test]
fn contract_ret_transfer_multi_candidate() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "use_pick");
    assert_contain(block, "NonNull(a)");
    assert_contain(block, "NonNull(b)");
    assert_contain(block, "Align(a, u8)");
    assert_contain(block, "Align(b, u8)");
}

#[test]
fn contract_ret_transfer_keeps_caller_locals() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "use_pick_len");
    assert_contain(block, "Init(b, u8, len)");
    assert_contain(block, "Init(a, u8, len)");
    assert_not_contain(block, "Init(b, u8, a)");
}

#[test]
fn contract_ret_transfer_addr_of() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "use_node_val_ref");
    assert_contain(block, "NonNull(&raw mut *(n).val)");
}

#[test]
fn contract_ret_transfer_field_value() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "use_node_ptr");
    assert_contain(block, "NonNull(*(n).ptr)");
}

#[test]
fn contract_ret_transfer_prefix_projection() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "use_id_pair");
    assert_contain(block, "NonNull(s.a)");
    assert_contain(block, "Align(s.a, u8)");
}

#[test]
fn contract_ret_transfer_binary_candidate() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "use_inc");
    assert_contain(block, "Init(p, u8, n Add 1)");
}

#[test]
fn contract_ret_transfer_generic_field() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "use_wrap");
    assert_contain(block, "Init(p, T, len)");
    assert_contain(block, "NonNull(p)");
}

#[test]
fn contract_ret_transfer_imprecise_degrades() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "use_offset_ptr");
    assert_contain(block, "Init(?, u8, len)");
    assert_contain(block, "Allocated(?, u8, len)");
    assert_contain(block, "(partial)");
    assert_contain(block, "unknown_return: true");
    assert_contain(block, "partial_contract: true");
    assert_not_contain(block, "NonNull(?");
}

#[test]
fn contract_dump_json_unknown_return() {
    let _ =
        std::fs::remove_file(project_path("analyze/contract_simple").join("api_contracts.json"));
    let _ = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT_DUMP);
    let json =
        std::fs::read_to_string(project_path("analyze/contract_simple").join("api_contracts.json"))
            .expect("read api_contracts.json fail");
    let block = json_api_block(&json, "use_offset_ptr");
    assert_contain(block, "\"unknown_return\": true");
    assert_contain(block, "\"partial\": true");
}

#[test]
fn contract_kill_keeps_resolvable_temp_operand() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "kill_keeps_temp_operand");
    assert_contain(block, "Init(?, u8, len Add 1)");
    assert_contain(block, "(partial)");
    assert_contain(block, "unsupported_assign: true");
}

#[test]
fn contract_ret_transfer_partial_operand() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "use_opaque_len");
    // The pointer operand stays precise; only the length degrades.
    assert_contain(block, "Init(p, u8, ?)");
    assert_contain(block, "NonNull(p)");
    assert_contain(block, "(partial)");
    assert_contain(block, "unknown_return: true");
}

#[test]
fn contract_ret_transfer_simultaneous_identity() {
    let output = run_with_args("analyze/contract_simple", CMD_ANALYZE_CONTRACT);
    let block = contract_block(&output, "use_same_place");
    // `q` fills both ptr and len: each candidate must be used for BOTH
    // occurrences, never cross-combined.
    assert_contain(block, "Init(b, u8, b)");
    assert_contain(block, "Init(a, u8, a)");
    assert_not_contain(block, "Init(b, u8, a)");
    assert_not_contain(block, "Init(a, u8, b)");
}

#[test]
fn contract_nested_mutation_instantiates_summary_once() {
    let output = run_with_watchdog(
        "analyze/contract_simple",
        &["analyze", "contract", "--glob", "use_generic_vec_ptr"],
    );
    assert_contain(&output, "API: use_generic_vec_ptr:");
}

#[test]
fn contract_sanitize_prefix_uses_instantiated_place() {
    let output = run_with_watchdog(
        "analyze/contract_simple",
        &["analyze", "contract", "--glob", "nested_mut_as_ref"],
    );
    assert_contain(&output, "API: nested_mut_as_ref:");
    assert_contain(&output, "NonNull(");
}

// ===============Mutation Analysis Tests==============

/// Extract the report block for one API: from its `API: <api>:` header to the
/// next `API: ` header (or end of output). Empty string if the API is absent.
fn mutation_block<'a>(output: &'a str, api: &str) -> &'a str {
    let marker = format!("API: {api}:");
    let Some(pos) = output.find(&marker) else {
        return "";
    };
    let rest = &output[pos + marker.len()..];
    match rest.find("API: ") {
        Some(end) => &rest[..end],
        None => rest,
    }
}

/// Extract one API entry from the dumped JSON: from `"api": "<api>"` to the
/// next `"api": "` (or end of file). Empty string if the API is absent.
fn json_api_block<'a>(json: &'a str, api: &str) -> &'a str {
    let marker = format!("\"api\": \"{api}\"");
    let Some(pos) = json.find(&marker) else {
        return "";
    };
    let rest = &json[pos..];
    let end = rest[1..]
        .find("\"api\": \"")
        .map(|i| i + 1)
        .unwrap_or(rest.len());
    &rest[..end]
}

#[test]
fn mutation_pointer_wrapper_transmute_stays_precise() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let nn = mutation_block(&output, "nn_as_ptr");
    assert_contain(nn, "returns: ret = n");
    assert_not_contain(nn, "Depend(");
    let vp = mutation_block(&output, "vec_as_ptr");
    assert_contain(vp, "returns: ret = v.buf.inner.ptr");
    assert_not_contain(vp, "Depend(");
    let vl = mutation_block(&output, "vec_len");
    assert_contain(vl, "returns: ret = v.len");
}

#[test]
fn mutation_report_header_and_glob() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    assert_contain(&output, "Mutation Report:");
    let globbed = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION_GLOB);
    // Glob keeps only APIs matching `*direct*`: the direct write is in, the
    // raw-pointer write (which also has a write) is filtered out.
    assert_contain(&globbed, "API: S::direct_field_write:");
    assert_not_contain(&globbed, "API: raw_ptr_write:");
}

#[test]
fn mutation_direct_field_write() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::direct_field_write");
    assert_contain(block, "mutates: self.a");
}

#[test]
fn mutation_by_value_param_now_reports_ret() {
    // By-value parameter writes stay callee-local (`mutates:` must be absent).
    // Returning the whole local after `x.a = 1` distributes the tracked field
    // fact onto the return place (controller-blessed; more precise than a
    // whole-`ret` Depend).
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::by_value_param");
    assert_contain(block, "returns: ret.a = 1  (S::a)");
    assert_not_contain(block, "mutates:");
}

#[test]
fn mutation_constructor_reports_ret_fields() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::new");
    assert_contain(block, "returns: ret.a = 0  (S::a)");
    assert_contain(block, "returns: ret.b = 0  (S::b)");
    assert_not_contain(block, "mutates:");
}

#[test]
fn mutation_raw_ptr_whole_pointee() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "raw_ptr_write");
    assert_contain(block, "mutates: *p");
}

#[test]
fn mutation_reborrow_chain() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::reborrow_chain");
    assert_contain(block, "mutates: self.a");
}

#[test]
fn mutation_reassign_kills() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::reassign_kills");
    assert_contain(block, "mutates: self.b");
    assert_not_contain(block, "mutates: self.a");
}

#[test]
fn mutation_ptr_param_copy() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "ptr_param_copy");
    assert_contain(block, "mutates: *p");
}

#[test]
fn mutation_index_write_array_truncates() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::index_write_array");
    assert_contain(block, "mutates: self.buf");
}

#[test]
fn mutation_mono_groups_instances_under_generic_api() {
    let output = run_with_args("analyze/mono", CMD_ANALYZE_MUTATION_MONO);
    let block = mutation_block(&output, "write_generic");
    assert_contain(block, "Mono: write_generic::<u8>:");
    assert_contain(block, "mutates: *slot = value");
    assert_not_contain(block, "Mono: write_generic::<T>:");
}

#[test]
fn mutation_mono_dump_nests_results_under_generic_api() {
    let path = project_path("analyze/mono").join("api_mutations.json");
    let _ = std::fs::remove_file(&path);
    let _ = run_with_args("analyze/mono", CMD_ANALYZE_MUTATION_MONO_DUMP);
    let json = std::fs::read_to_string(path).expect("read mono mutation JSON");
    let report: serde_json::Value = serde_json::from_str(&json).expect("parse mono mutation JSON");
    let api = report["apis"]
        .as_array()
        .unwrap()
        .iter()
        .find(|entry| entry["api"] == "write_generic")
        .expect("generic API entry");
    let monos = api["monos"].as_array().expect("mono API array");
    let mono = monos
        .iter()
        .find(|entry| entry["api"] == "write_generic::<u8>")
        .expect("u8 mono API entry");
    assert!(!mono["mutations"].as_array().unwrap().is_empty());
}

#[test]
fn mutation_mono_uses_pruned_graph() {
    let path = project_path("analyze/mono_pruned").join("api_mutations.json");
    let _ = std::fs::remove_file(&path);
    let _ = run_with_args("analyze/mono_pruned", CMD_ANALYZE_MUTATION_MONO_DUMP);
    let json = std::fs::read_to_string(path).expect("read pruned mono mutation JSON");
    let report: serde_json::Value = serde_json::from_str(&json).expect("parse mono mutation JSON");
    let api = report["apis"]
        .as_array()
        .unwrap()
        .iter()
        .find(|entry| entry["api"] == "write_generic")
        .expect("generic API entry");
    let monos = api["monos"].as_array().expect("mono API array");
    assert!(
        !monos.is_empty() && monos.len() < 408,
        "mutation --mono should discard instances from the unpruned graph"
    );
}

#[test]
fn mutation_dump_json_creates_file() {
    // Drop any stale dump first (the fixture artifact is committed): the read
    // below must only succeed because the live run recreated the file.
    let _ =
        std::fs::remove_file(project_path("analyze/mutation_simple").join("api_mutations.json"));
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION_DUMP);
    assert_not_contain(&output, "Mutation Report:");
    let json =
        std::fs::read_to_string(project_path("analyze/mutation_simple").join("api_mutations.json"))
            .expect("read api_mutations.json fail");
    assert_contain(&json, "\"apis\"");
}

#[test]
fn mutation_cell_set_via_table() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::cell_set");
    assert_contain(block, "mutates: self.cell = 1");
}

#[test]
fn mutation_refcell_write_via_table() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::refcell_write");
    assert_contain(block, "mutates: self.refcell = 1");
}

#[test]
fn mutation_cell_as_ptr_write() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::cell_as_ptr_write");
    assert_contain(block, "mutates: self.cell = 1");
}

#[test]
fn mutation_table_value_relations() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    assert_contain(
        mutation_block(&output, "S::cell_set"),
        "mutates: self.cell = 1",
    );
    assert_contain(
        mutation_block(&output, "S::refcell_write"),
        "mutates: self.refcell = 1",
    );
    assert_contain(
        mutation_block(&output, "S::cell_as_ptr_write"),
        "mutates: self.cell = 1",
    );
    assert_contain(
        mutation_block(&output, "atomic_store_api"),
        "mutates: *a = 1",
    );
    assert_contain(
        mutation_block(&output, "atomic_swap_api"),
        "mutates: *a = Depend([*a])",
    );
}

#[test]
fn mutation_rc_make_mut() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::rc_make_mut");
    assert_contain(block, "mutates: self.rc");
}

#[test]
fn mutation_index_write_vec() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::index_write_vec");
    assert_contain(block, "mutates: self.vec");
}

#[test]
fn mutation_cell_get_copy_not_aliased() {
    // `Cell::get` returns a by-value copy, so writing through `&mut copy` must
    // not be attributed to `self.cell`. The API has no writes; if it is absent
    // from the report the block is empty (which also satisfies the assertions).
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::cell_get_copy");
    assert_not_contain(block, "mutates: self.cell");
    assert_not_contain(block, "self.cell");
}

#[test]
fn mutation_refcell_value_chain_targets_inner() {
    // The value chain must descend RefCell -> UnsafeCell to the wrapped `Inner`
    // (by field name `value`), so the field write names `self.refcell_inner.x`.
    // Asserting prefix + `.x` + absence of the borrow-flag field keeps this
    // valid after Task 6 folds the transparent wrapper hops.
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::refcell_partial");
    assert_contain(block, "mutates: self.refcell_inner");
    assert_contain(block, ".x");
    assert_not_contain(block, "borrow");
}

#[test]
fn mutation_type_level_chain_text() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::direct_field_write");
    assert_contain(block, "mutates: self.a = 1  (S::a)");
    // Cell 字段的 UnsafeCell 尾跳被折叠：不出现 self.cell.value
    let cell_block = mutation_block(&output, "S::cell_set");
    assert_contain(cell_block, "mutates: self.cell = 1  (S::cell)");
    assert_not_contain(cell_block, ".value");
}

#[test]
fn mutation_json_fields() {
    let _ = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION_DUMP);
    let json =
        std::fs::read_to_string(project_path("analyze/mutation_simple").join("api_mutations.json"))
            .expect("read api_mutations.json fail");
    assert_contain(&json, "\"place\": \"self.a\"");
    assert_contain(&json, "\"field\": \"a\"");
    assert_contain(&json, "\"index\": 0");
    assert_contain(&json, "\"value\": \"1\"");
    assert_contain(&json, "\"returns\"");
}

#[test]
fn mutation_aggregate_write_is_field_sensitive() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "whole_and_field");
    // Aggregate literals decompose into field facts, so no whole-place key
    // exists; the assertion below checks the field fact's value is rendered.
    assert_contain(block, "mutates: *p.x");
    assert_not_contain(block, "mutates: *p =");
}

#[test]
fn mutation_relation_text() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::set_from");
    assert_contain(block, "mutates: self.a = src.x");
    let block = mutation_block(&output, "S::inc");
    assert_contain(block, "mutates: self.a = self.a + k");
    let block = mutation_block(&output, "S::shl");
    assert_contain(block, "mutates: self.a = self.a << k");
    let block = mutation_block(&output, "S::choose");
    assert_contain(block, "mutates: self.a = src.x | src.y");
    let block = mutation_block(&output, "S::maybe_write");
    // render_value sorts rendered candidates, so the constant precedes the place.
    assert_contain(block, "mutates: self.a = 1 | self.a");
}

#[test]
fn mutation_nested_binary_parenthesized() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::nested_arith");
    // Precedence-aware printing: `(self.a + 1) * 2` must not flatten to
    // `self.a + 1 * 2`.
    assert_contain(block, "mutates: self.a = (self.a + 1) * 2");
}

#[test]
fn mutation_guard_wrapper_ret_derives() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    // The out-of-table wrapper returns a guard; its `ret_derives` come from
    // the call chain (`borrow_mut`'s table entry), not from a ret value
    // candidate, so extraction must carry `derivation[Local::ZERO]`.
    let block = mutation_block(&output, "S::borrow_guard");
    assert_contain(block, "returns: ret -> self.refcell");
    let block = mutation_block(&output, "S::write_via_guard");
    assert_contain(block, "mutates: self.refcell = 1");
}

#[test]
fn mutation_atomic_swap_depends_on_arg() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "atomic_swap_var");
    // Canonical order: `*a` (local 1) before `v` (local 2).
    assert_contain(block, "mutates: *a = Depend([*a, v])");
}

#[test]
fn mutation_ret_values_and_pointees() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "identity");
    assert_contain(block, "returns: ret = x");
    let block = mutation_block(&output, "S::make_pair");
    assert_contain(block, "returns: ret.x = self.a  (Pair::x)");
    assert_contain(block, "returns: ret.y = 0  (Pair::y)");
}

#[test]
fn mutation_field_ptr_addr_of() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::field_ptr");
    // Whole `ret` has no type chain of its own: the suffix comes from the
    // single distinct AddrOf target.
    assert_contain(block, "returns: ret = &mut self.a  (S::a)");
    assert_not_contain(block, "ret -> self.a");
}

#[test]
fn mutation_relation_values_in_json() {
    let _ = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION_DUMP);
    let json =
        std::fs::read_to_string(project_path("analyze/mutation_simple").join("api_mutations.json"))
            .expect("read api_mutations.json fail");
    assert_contain(&json, "\"value\": \"v\"");
    assert_contain(&json, "\"returns\"");
}

#[test]
fn mutation_rebind_param_targets_new_pointee() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::rebind_param");
    assert_contain(block, "mutates: *q");
    assert_not_contain(block, "mutates: *p");
}

#[test]
fn mutation_pointer_copy_not_pointee() {
    let _ = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION_DUMP);
    let json =
        std::fs::read_to_string(project_path("analyze/mutation_simple").join("api_mutations.json"))
            .expect("read api_mutations.json fail");
    // `*out = p` copies the pointer value (`p`), never the pointee (7).
    let block = json_api_block(&json, "store_ptr_after_write");
    assert_contain(block, "\"place\": \"*out\"");
    assert_contain(block, "\"value\": \"p\"");
    // No fabricated deref-of-pointer return fact (`raw_id_after_write`).
    let raw_block = json_api_block(&json, "raw_id_after_write");
    assert_not_contain(raw_block, "\"place\": \"*ret\"");
}

#[test]
fn mutation_addr_of_resolves_reborrow_chain() {
    let _ = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION_DUMP);
    let json =
        std::fs::read_to_string(project_path("analyze/mutation_simple").join("api_mutations.json"))
            .expect("read api_mutations.json fail");
    // `&mut self.a` passes through reborrow temps; the ret fact must name the
    // signature place, not die as `Depend([])`.
    let block = json_api_block(&json, "S::field_ptr_after_write");
    assert_contain(block, "\"value\": \"&mut self.a\"");
}

#[test]
fn mutation_aggregate_return_fields() {
    let _ = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION_DUMP);
    let json =
        std::fs::read_to_string(project_path("analyze/mutation_simple").join("api_mutations.json"))
            .expect("read api_mutations.json fail");
    // The aggregate return of `make_pair_args` is replayed field-wise through
    // the caller's `*out = p`, not collapsed to one whole-place fact.
    assert_contain(&json, "\"place\": \"out.x\"");
    assert_contain(&json, "\"place\": \"out.y\"");
}

#[test]
fn mutation_via_helper_summary() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::via_helper");
    assert_contain(block, "mutates: self.a");
}

#[test]
fn mutation_recursion_terminates() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "recursive");
    assert_contain(block, "mutates: *n");
    assert_contain(block, "recursion: true");
}

#[test]
fn mutation_divergent_recursion_depth_cap() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "divergent");
    assert_contain(block, "recursion: true");
    assert_not_contain(block, "mutates:");
}

#[test]
fn mutation_indirect_call_flagged() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "indirect_call_api");
    assert_contain(block, "indirect_call: true");
}

#[test]
fn mutation_unknown_callee_flagged() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "unknown_callee_api");
    assert_contain(block, "unknown_callee: true");
    assert_not_contain(block, "mutates:");
}

#[test]
fn mutation_mutual_recursion_terminates() {
    // 2-cycle: m_a -> m_b -> m_a. The Kleene convergence check must compare
    // like-for-like (recursion flag applied to BOTH the fresh value and the
    // cached one), otherwise this never converges and the analyzer hangs.
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block_a = mutation_block(&output, "m_a");
    assert_contain(block_a, "mutates: *x");
    assert_contain(block_a, "recursion: true");
    let block_b = mutation_block(&output, "m_b");
    assert_contain(block_b, "mutates: *x");
    assert_contain(block_b, "recursion: true");
}

#[test]
fn mutation_box_content_write() {
    // C1: `**b = 1` through `&mut Box<i32>`. MIR degrades the deref to
    // `load (box.0: Unique<i32>)` + BoxDerefTransmute cast; the write must be
    // attributed to the box content (`*b`), not silently dropped.
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "box_content_write");
    assert_contain(block, "mutates: *b");
}

#[test]
fn mutation_boxed_field_write() {
    // C1: `*self.boxed = 1` — the write lands on the box content and must not
    // render any Box-internal field hop (`.0`) nor the Box type in the chain.
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::boxed_field_write");
    assert_contain(block, "mutates: *self.boxed");
    assert_not_contain(block, ".0");
    assert_not_contain(block, "Box::");
}

#[test]
fn mutation_atomic_store_via_table() {
    // C2(b): `AtomicUsize::store` must hit the hand-written atomic row and
    // report a write to `*a` (not silently no-op).
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "atomic_store_api");
    assert_contain(block, "mutates: *a = 1");
}

#[test]
fn mutation_atomic_swap_via_table() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "atomic_swap_api");
    assert_contain(block, "mutates: *a = Depend([*a])");
}

#[test]
fn mutation_direct_intrinsic_flagged() {
    // C2(a): a direct `std::intrinsics::atomic_store` call is not covered by
    // the table; intrinsics' MIR is an effect-free stub, so the callee must be
    // treated as unknown (empty writes + unknown_callee) instead of silently
    // producing an empty, unflagged summary.
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "intrinsic_atomic_store_api");
    assert_contain(block, "unknown_callee: true");
    assert_not_contain(block, "mutates:");
}

#[test]
fn mutation_slice_get_unchecked_mut_write() {
    // I1: `[T]::get_unchecked_mut` ret-derives `*arg0` (the slice), so the
    // element write truncates to the container field `self.buf`.
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::slice_get_unchecked_mut_write");
    assert_contain(block, "mutates: self.buf");
}

#[test]
fn mutation_vec_get_mut_iflet() {
    // I1: `[T]::get_mut` (reached via Vec deref) + if-let payload read through
    // the container rule.
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::vec_get_mut_iflet");
    assert_contain(block, "mutates: self.vec");
}

#[test]
fn mutation_vec_get_unchecked_mut_write() {
    // I1: `Vec::get_unchecked_mut` ret-derives `*arg0` (the Vec).
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::vec_get_unchecked_mut_write");
    assert_contain(block, "mutates: self.vec");
}

#[test]
fn mutation_write_via_accessor_resolved() {
    // I2: out-of-table pointer-returning callee. Task 3 auto-derives the
    // accessor's `ret_derives` at extraction, so the write through the
    // returned `&mut i32` now resolves to `self.b`.
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::write_via_accessor");
    assert_contain(block, "mutates: self.b = 1");
}

#[test]
fn mutation_unsafecell_get_write() {
    // Regression for the gated `core::cell::get` branch: `UnsafeCell::get`
    // ret-derives `(*arg0).value`, so the pointee write names `self.u`.
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    let block = mutation_block(&output, "S::unsafecell_get_write");
    assert_contain(block, "mutates: self.u");
}

#[test]
fn mutation_depend_and_widening() {
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);

    let block = mutation_block(&output, "not_api");
    assert_contain(block, "mutates: *p = Depend([*q])");
    assert_contain(block, "unsupported_rvalue: true");

    let block = mutation_block(&output, "loop_accum");
    // k flows through Range.end = k -> _6 -> &mut _6 -> Iterator::next; the
    // unknown next call conservatively merges all Deref old values with argument
    // dependencies (spec:351), so k is a data dependency, not switchInt control dependence.
    assert_contain(block, "mutates: *p = Depend([*p, k])");
    assert_contain(block, "widened: true");

    let block = mutation_block(&output, "unknown_ret");
    assert_contain(block, "mutates: *p = Depend([q])");
    assert_contain(block, "unknown_callee: true");

    // The indirect callee's destination depends on the function pointer and
    // the actual argument only (data dependencies, not control dependencies).
    let block = mutation_block(&output, "indirect_ret");
    assert_contain(block, "mutates: *p = Depend([f, q])");
    assert_contain(block, "indirect_call: true");

    let block = mutation_block(&output, "S::raw_field_ptr");
    assert_contain(block, "returns: ret = &raw mut self.a");
}

#[test]
fn mutation_from_raw_parts_table() {
    // `&[u8]` is a fat pointer: a thin `AddrOf` would drop the length. The
    // table row supplies the pointee derivation and the [ptr, len] dependency
    // set, so the report uses Depend plus an explicit pointee line.
    let output = run_with_args("analyze/mutation_simple", CMD_ANALYZE_MUTATION);
    for api in ["from_raw_parts_api", "from_raw_parts_mut_api"] {
        let block = mutation_block(&output, api);
        assert_contain(block, "returns: ret = Depend([ptr, len])");
        assert_contain(block, "returns: ret -> *ptr");
    }
}

// ===============Write Analysis Tests==============
static WRITE_REPORT: std::sync::LazyLock<serde_json::Value> = std::sync::LazyLock::new(|| {
    let dir = "analyze/write";
    let path = project_path(dir).join("target/write-results.json");
    let output = run_with_watchdog(
        dir,
        &["analyze", "write", "--dump", "target/write-results.json"],
    );
    assert_contain(&output, "Write report dumped");
    serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap()
});

fn write_fixture_api(name: &str) -> &'static serde_json::Value {
    WRITE_REPORT["apis"]
        .as_array()
        .unwrap()
        .iter()
        .find(|a| a["api"] == name)
        .unwrap_or_else(|| panic!("missing write fixture API {name}"))
}

fn assert_write_paths(name: &str, expected: &[&str]) {
    let api = write_fixture_api(name);
    let actual: Vec<_> = api["writes"]
        .as_array()
        .unwrap()
        .iter()
        .map(|w| w["path"].as_str().unwrap())
        .collect();
    assert_eq!(actual, expected, "{name}: {api}");
}

fn assert_no_write_gaps(name: &str) {
    let api = write_fixture_api(name);
    let gaps = api["gaps"].as_object().unwrap();
    assert!(
        !gaps.is_empty() && gaps.values().all(|v| v == false),
        "{api}"
    );
}

#[test]
fn write_analysis_nested_loops() {
    let cases: &[(&str, &[&str])] = &[
        ("nested_loop_fields", &["(*_1).0.0", "(*_1).0.1"]),
        ("nested_loop_inner_rebind", &["(*_1).0", "(*_1).1"]),
        ("nested_loop_outer_rebind", &["(*_1).0", "(*_1).1"]),
        ("nested_loop_rotate", &["(*_1).0", "(*_1).1", "(*_2).0"]),
        ("nested_loop_exits", &["(*_1).0", "(*_1).1", "(*_2).1"]),
        ("nested_loop_call", &["(*_1).0.0"]),
        ("nested_loop_vec", &["(*_1)[*][*].1"]),
        ("nested_loop_local", &[]),
    ];
    for &(name, paths) in cases {
        assert_write_paths(name, paths);
        assert_no_write_gaps(name);
    }
    let element = &write_fixture_api("nested_loop_vec")["writes"][0];
    assert_eq!(element["place"], "grid[*][*].y");
    assert_eq!(element["fields"], serde_json::json!([1]));
}

#[test]
fn write_analysis_missing_mir() {
    let cases: &[(&str, &[&str])] = &[
        ("foreign", &["(*_1).0", "(*_1).1"]),
        ("missing_pair", &["(*_1).0"]),
        ("missing_element", &["(*_1).1[*]"]),
        ("missing_owned", &["(*_1.0)"]),
        ("missing_borrowed", &["(*_1)", "(*(*_1).0)"]),
        ("missing_rebound", &["(*_1)", "(*_1).0", "(*_2)"]),
        (
            "missing_branch",
            &["(*_1)", "(*_1).0", "(*(*_1).0)", "(*_2)"],
        ),
        ("missing_shared", &[]),
        ("missing_double", &["(*_1)", "(*(*_1))", "(*_2)"]),
        ("missing_elements", &["(*_1)", "(*(*_1)[*])"]),
        ("missing_raw", &[]),
        ("missing_local", &[]),
        ("missing_local_ref", &["(*_1)"]),
        ("missing_forward", &["(*(*_1).0).0", "(*(*_1).0).1"]),
        ("missing_associated", &["(*_1.0)"]),
    ];
    for &(name, paths) in cases {
        assert_write_paths(name, paths);
        let api = write_fixture_api(name);
        assert_eq!(api["gaps"]["unknown_callee"], true, "{api}");
        assert_eq!(api["gaps"]["unresolved_ref"], false, "{api}");
    }
    assert_eq!(
        write_fixture_api("missing_raw")["gaps"]["raw_pointer"],
        true
    );
    assert_eq!(
        write_fixture_api("missing_forward")["gaps"]["cross_call_rebinding"],
        false
    );
    let recursive = write_fixture_api("missing_recursive");
    assert_eq!(recursive["gaps"]["truncated"], true);
    assert_eq!(recursive["writes"][0]["path"], "(*_1)");
    assert!(recursive["writes"].as_array().unwrap().len() > 1);
    assert_write_paths("dynamic_call", &[]);
    assert_eq!(
        write_fixture_api("dynamic_call")["gaps"]["unknown_callee"],
        true
    );
    assert_write_paths("replace_associated", &["(*_1)", "(*_2.0).0"]);
    assert_no_write_gaps("replace_associated");
    assert_write_paths("std_identity", &[]);
    assert_no_write_gaps("std_identity");
    assert_eq!(
        write_fixture_api("std_identity")["ret_refs"][0]["targets"][0],
        "(*_1).0"
    );
}

#[test]
fn write_analysis_external_mir_availability() {
    let run = |flags| {
        run_with_env(
            "analyze/write",
            &["analyze", "write", "--glob", "external_update"],
            &[("CARGO_ENCODED_RUSTFLAGS", flags)],
        )
    };
    let opaque = run("-Zalways-encode-mir=no");
    assert_contain(&opaque, "writes: *p  ((*_1))");
    assert_not_contain(&opaque, "writes: p.1");
    assert_contain(&opaque, "partial: unknown_callee");

    let visible = run("-Zalways-encode-mir=yes");
    assert_contain(&visible, "writes: p.1  ((*_1).1)");
    assert_not_contain(&visible, "writes: *p");
    assert_not_contain(&visible, "partial:");
}

#[test]
fn write_analysis_paths_and_gaps() {
    let apis = WRITE_REPORT["apis"].as_array().unwrap();
    let api = write_fixture_api;
    let check = assert_write_paths;
    let gap = |name: &str, flag: &str| {
        assert_eq!(api(name)["gaps"][flag], true, "{name}: {}", api(name));
    };

    assert!(
        !apis
            .iter()
            .any(|a| a["api"].as_str().unwrap().ends_with("_dummy"))
    );
    for name in [
        "owned",
        "owned_vec",
        "vec_borrow",
        "get",
        "returned_pair",
        "raw",
        "raw_method",
        "atomic",
        "lock",
        "unknown_slot",
    ] {
        check(name, &[]);
    }
    check("wrapper", &["(*_1.0).0"]);
    check("via_wrapper", &["(*_1).0.0"]);
    check("parent", &["(*_1)", "(*_1).0"]);
    check("last", &["(*_1).1"]);
    check("double", &["(*_1)", "(*_2).0"]);
    check("double_whole", &["(*(*_1))"]);
    assert_eq!(api("double_whole")["writes"][0]["place"], "**p");
    check("rebind", &["(*_1).0", "(*_2).0"]);
    check("maybe_rebind", &["(*_1).0", "(*(*_1).0).0", "(*_2).0"]);
    check("replace_wrapper", &["(*_1)", "(*_2.0).0"]);
    check("variants", &["(*_1)<variant0>.0.0", "(*_1)<variant1>.0.0"]);
    assert_eq!(api("variants")["writes"][0]["place"], "e<Left>.0.x");
    for name in [
        "branches",
        "choose",
        "looped",
        "rec_a",
        "rec_b",
        "custom_index",
    ] {
        check(name, &["(*_1).0", "(*_1).1"]);
    }
    check("change_x", &["(*_1).0"]);
    check("change_y", &["(*_1).1"]);
    check("nested", &["(*_1).0.0"]);
    check("projected_return", &["(*_1).1"]);
    assert_eq!(api("get")["ret_refs"][0]["targets"][0], "(*_1).0");
    assert_eq!(api("returned_pair")["ret_refs"][1]["slot"], "_0.1");
    check("array_refs", &["(*_1)", "(*_2)"]);
    check("replace_array", &["(*_1)", "(*_2).0", "(*_3).0"]);
    check("replace_element", &["(*_1)[*]", "(*(*_1)[*]).0", "(*_2).0"]);
    for name in ["array_slice", "slice", "subslice"] {
        check(name, &["(*_1)[*].0"]);
    }
    check("slice_pattern", &["(*_1)[*].0", "(*_1)[*].1"]);
    for name in ["vec_write", "vec_slice", "as_mut_slice"] {
        check(name, &["(*_1).1[*].0"]);
    }
    check("vec_get", &["(*_1).1[*].1"]);
    assert_eq!(api("vec_write")["writes"][0]["place"], "s.buf[*].x");
    assert_eq!(
        api("vec_write")["writes"][0]["fields"],
        serde_json::json!([1, 0])
    );
    for name in [
        "nested",
        "maybe_rebind",
        "rec_a",
        "vec_get",
        "vec_borrow",
        "change_x",
    ] {
        assert_no_write_gaps(name);
    }
    for name in [
        "after_redirect",
        "restored",
        "spin",
        "cell",
        "unknown_branch",
        "known_unknown",
        "diverging_instances",
    ] {
        check(name, &["(*_1).0"]);
    }
    gap("after_redirect", "cross_call_rebinding");
    gap("after_redirect", "unresolved_ref");
    gap("diverging_instances", "truncated");
    gap("unknown_branch", "indirect_call");
    gap("unknown_slot", "indirect_call");
    gap("unknown_slot", "unresolved_ref");
    gap("known_unknown", "indirect_call");
    gap("cell", "interior_mutability");
    gap("atomic", "interior_mutability");
    gap("lock", "interior_mutability");
    gap("raw", "raw_pointer");
    gap("raw_method", "raw_pointer");
}

#[test]
fn write_analysis_filter_and_text() {
    let output = run_with_args(
        "analyze/write",
        &["analyze", "write", "--glob", "vec_write"],
    );
    assert_contain(&output, "Write Report:");
    assert_contain(&output, "writes: s.buf[*].x  ((*_1).1[*].0)");
    assert_not_contain(&output, "vec_get");
}

#[test]
fn write_analysis_mono() {
    let output = run_with_args(
        "analyze/mono",
        &["analyze", "write", "--mono", "--glob", "write_generic"],
    );
    assert_contain(&output, "write_generic::<u8>");
    assert_contain(&output, "writes: *slot  ((*_1))");
}
