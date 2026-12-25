import Lake
open Lake DSL

package «xsinv-lean» where
  -- No dependencies: the prototype uses Lean's core BitVec library only.

@[default_target]
lean_lib XSinV where
  roots := #[`XSinV]
