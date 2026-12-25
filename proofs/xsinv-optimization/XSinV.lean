import XSinV.Opt.FinalTheorem
import XSinV.Opt.KLiteralBridge

/-!
# xsinv Lean 4 proof — release root

`lake build` builds the final corrected-enumeration K32 theorem
(`XSinV.Opt.K32Results_eq_preimage_KBaseCorrected` in
`XSinV/Opt/FinalTheorem.lean`) and the literal VP-table bridge
(`XSinV.Opt.K32Results_VPBaseLiteral_eq_preimage_unconditional` in
`XSinV/Opt/KLiteralBridge.lean`), together with everything they import.

The module `XSinV.Opt.FinalAxiomAudit` is a standalone audit file, not imported
here; the CI workflow runs it with `lake env lean`.
-/
