import Lake
open Lake DSL

package "SortNet" where
  version := v!"0.1.0"

@[default_target]
lean_lib «SortNet» where
  moreLeanArgs := #["-j", "1"]
