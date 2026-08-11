import Lake
open Lake DSL

package «eep_rh» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "5eec30bc56ed5a23be2e27c544a949ba0bceddeb"

@[default_target]
lean_lib EEPRH
