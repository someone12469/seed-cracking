import XSinV.Opt.KEnumInterface

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-!
# The zero-base atom contribution

The coefficient vector with only atom coordinates equal to `z` produces the
same word as `deltaOfZ z`.  This is a closed 1024-point kernel check.
-/

namespace XSinV.Opt

def deltaPart (z : Z10) : W40 :=
  linCombWith B40 (coeffOfParams 0 0 z (fun _ => false))

theorem deltaPart_eq_deltaOfZ :
    ∀ z : Z10, deltaPart z = deltaOfZ z := by
  decide

end XSinV.Opt
