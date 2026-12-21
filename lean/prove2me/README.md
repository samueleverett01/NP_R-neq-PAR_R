# Prove2Me migration tooling

Scripts that turn `lean/ClassSeparations` into a Prove2Me upload: one
definition bundle per module, one theorem stub per node, one solution per node.
They follow the "upload full project" playbook of the Prove2Me workspace.

Set `P2M_WORKSPACE` to the Prove2Me workspace (default `~/prove2me_workspace`).
The workspace holds a copy of `ClassSeparations/` and a `migrate/` directory
for intermediate files.

| File | Purpose |
|---|---|
| `extract_decl_graph.lean` | Stage 1: declaration graph of the compiled project. |
| `extract_sketch_info.lean` | Stage 2: per-file source facts (declarations, commands, references). |
| `load.py` | Joins both stages into units with type and value dependencies. |
| `plan.py` | Chooses definition bundles, theorem nodes, and inline helpers. |
| `gen.py` | Writes `Definitions/`, `Theorems/`, `Solutions/`, and `migrate/manifest.json`. |
| `dump_types.lean` | Prints elaborated types of named constants. |
| `typediff.py`, `typediff_sol.py` | Compare generated statement types with the originals. |
| `metadata_brief.md` | Instructions used to draft titles, natural-language statements and tags. |
| `meta.py` | Checks the drafted metadata and compiles it into `migrate/meta/meta.json`. |
| `upload.py` | Idempotent uploader: definitions, theorem stubs, then solutions leaves-first. |
| `mission/` | Draft of the mission description. |

Result on this branch: 60 definition bundles, 306 theorem nodes, 306 solutions.
All build under Lean v4.33.1 / Mathlib `0df444a`, and every generated statement
has the same elaborated type as its original, up to names of auxiliary
constants.
