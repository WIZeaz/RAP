use clap::{Args, Subcommand, ValueEnum};
use std::path::PathBuf;

pub const DEFAULT_POSTFIX_REPEAT: usize = 0;

#[derive(Debug, Clone, Args)]
pub struct AdgArgs {
    #[arg(long)]
    /// Include private APIs in the API graph. By default, only public APIs are included.
    pub include_private: bool,
    #[arg(long)]
    /// Include unsafe APIs in API graph. By default, only safe APIs are included.
    pub include_unsafe: bool,
    /// Include Drop trait in API graph. By default, Drop is not included.
    #[arg(long)]
    pub include_drop: bool,
    /// Include unstable APIs in API graph. By default, unstable APIs except allocator_api are excluded.
    #[arg(long)]
    pub include_unstable_api: bool,
    /// The maximum number of iterations to search for generic APIs.
    #[arg(long, default_value_t = 10)]
    pub max_iteration: usize,
    /// The path to dump the API graph to. Output format is decided by extension suffix.
    /// default PATH = `./api_graph.dot`.
    #[arg(long, default_missing_value = "./api_graph.dot", value_name = "PATH")]
    pub dump: Option<PathBuf>,
}

#[derive(Debug, Clone, Copy, ValueEnum)]
pub enum AliasStrategyKind {
    /// meet-over-paths (default)
    Mop,
    /// maximum-fixed-point
    Mfp,
}

// use command string to automatically generate help messages
#[derive(Debug, Clone, Subcommand)]
pub enum AnalysisKind {
    /// perform alias analysis (meet-over-paths by default)
    Alias {
        /// specify the alias analysis strategy
        #[arg(short, long, default_value = "mop")]
        strategy: AliasStrategyKind,
    },
    /// generate API dependency graphs
    Adg(AdgArgs),
    /// perform safety flow analysis (unsafety propagation graph)
    #[clap(name = "safetyflow")]
    SafetyFlow {
        /// render safety flow graphs as PNG images (requires Graphviz)
        #[arg(short, long)]
        draw: bool,
    },
    /// perform safety flow analysis on the Rust standard library
    #[clap(name = "safetyflowstd")]
    SafetyFlowStd {
        /// render safety flow graphs as PNG images (requires Graphviz)
        #[arg(short, long)]
        draw: bool,
    },
    /// generate callgraphs
    Callgraph,
    /// collect std/core/alloc contracts reachable from each public API via the callgraph
    Contract {
        /// glob pattern to filter API function names (e.g. "my_crate::*")
        #[arg(long)]
        glob: Option<String>,
        /// Analyze each monomorphic instance resolved by API dependency analysis.
        #[arg(long)]
        mono: bool,
        /// disable sanitize rules that drop contracts already guaranteed by
        /// how the pointer value was produced
        #[arg(long)]
        disable_sanitize: bool,
        /// dump the report as JSON.
        /// default PATH = `./api_contracts.json`.
        #[arg(
            long,
            default_missing_value = "./api_contracts.json",
            value_name = "PATH"
        )]
        dump: Option<PathBuf>,
    },
    /// field-sensitive mutation analysis: which argument fields each public API may write
    Mutation {
        /// glob pattern to filter API function names (e.g. "my_crate::*")
        #[arg(long)]
        glob: Option<String>,
        /// Analyze each monomorphic instance resolved by API dependency analysis.
        #[arg(long)]
        mono: bool,
        /// dump the report as JSON.
        /// default PATH = `./api_mutations.json`.
        #[arg(
            long,
            default_missing_value = "./api_mutations.json",
            value_name = "PATH"
        )]
        dump: Option<PathBuf>,
    },
    /// report field-sensitive writes through input references
    Write {
        /// Filter public APIs by glob.
        #[arg(long)]
        glob: Option<String>,
        /// Analyze instances resolved by API dependency analysis.
        #[arg(long)]
        mono: bool,
        /// Write JSON to PATH (default ./api_writes.json).
        #[arg(long, num_args = 0..=1, default_missing_value = "./api_writes.json", value_name = "PATH")]
        dump: Option<PathBuf>,
    },
    /// generate dataflow graphs
    Dataflow {
        /// print debug information during dataflow analysis
        #[arg(short, long)]
        debug: bool,
        /// render dataflow graphs as PNG images (requires Graphviz)
        #[arg(short, long)]
        draw: bool,
    },
    /// analyze if the type holds a piece of memory on heap
    #[clap(name = "heapowner")]
    HeapOwnership,
    /// extract path-sensitive CFG paths
    Paths {
        /// allow repeated SCC postfix segments (default 0)
        #[arg(long, default_value_t = DEFAULT_POSTFIX_REPEAT)]
        postfix_repeat: usize,
    },
    /// extract path constraints
    Pathcond,
    /// perform range analysis
    Range {
        /// print debug information during range analysis
        #[arg(short, long)]
        debug: bool,
    },
    /// print basic information of the crate, e.g., the number of APIs
    Scan,
    /// print the SSA form of the crate
    Ssa,
    /// print the MIR of the crate
    Mir,
    /// print the MIR of the crate in dot format
    DotMir,
}
