import XSinV.Opt.KEnum
import XSinV.Opt.K32

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

/-!
# Lane basis compatibility for the K enumeration

The literal `VP_LBASIS` table is the same nine-vector basis as `KLaneBasis` in
`K32.lean`.  The finite kernel check below shows that the lane contribution of
`coeffOfParams` is exactly `laneOffset KLaneBasis`.
-/

namespace XSinV.Opt

def lanePart (lane : Nat) : W40 :=
  linCombWith B40 (coeffOfParams 0 lane 0 (fun _ => false))

theorem lanePart_eq_laneOffset :
    ∀ k : Fin 512, lanePart k.val = laneOffset KLaneBasis k := by
  decide

end XSinV.Opt
