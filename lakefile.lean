import Lake
open Lake DSL

package «hurwitz-rank» where
  fixedToolchain := true
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from "mathlib"

-- Use only the transitive imports required by the present development,
-- leaving the unmodified OAI sources in their original directory.
lean_lib OAI where
  srcDir := "oai"

@[default_target] lean_lib HurwitzRank
