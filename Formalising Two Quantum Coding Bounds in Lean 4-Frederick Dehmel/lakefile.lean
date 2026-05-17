import Lake
open Lake DSL

package «quantum-singleton» where
  -- add package configuration options here

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.24.0"

-- Note: TCSlib dependency needs to be configured separately if available
-- require TCSlib from git "..." @ "..."

lean_lib «QuantumSingleton» where
  -- add library configuration options here

@[default_target]
lean_exe «quantum-singleton» where
  root := `Main
