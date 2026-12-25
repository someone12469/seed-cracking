import Lean
import XSinV.Opt.FinalTheorem
import XSinV.Opt.KLiteralBridge

/-!
# Axiom audit for the final corrected-enumeration K32 theorems

This file is part of the release snapshot of the frozen zero-activity-axiom Lean
proof.  It prints the exact axiom closure of every current headline theorem and
then fails (nonzero Lean exit status) if any closure contains a name other than
Lean's three standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

Run it from `proofs/xsinv-optimization` after `lake build`:

    lake env lean XSinV/Opt/FinalAxiomAudit.lean

The historical `_kernelG6*` assemblies and the old `KActivityLaws_all` theorem
are not part of this release snapshot; their native-axiom closures were only
contrast material in the research log.
-/

#print axioms XSinV.Opt.K32Results_eq_preimage_KBaseCorrected
#print axioms XSinV.Opt.K32Results_eq_preimage_KBaseCorrected_of_activity
#print axioms XSinV.Opt.K32Results_eq_preimage_KBaseCorrected_conditional
#print axioms XSinV.Opt.preimage_iff_exists_KPredAt_AcceptCircuit_recovered
#print axioms XSinV.Opt.K32Results_KBaseCorrected_iff
#print axioms XSinV.Opt.K32Results_KBaseCorrected_iff_enumeration
#print axioms XSinV.Opt.K32_final_summary
#print axioms XSinV.Opt.KBaseEnumerationCoversK_corrected
#print axioms XSinV.Opt.KPredAt_exact_card
#print axioms XSinV.Opt.KActivityKernel.G6_exact_kernel
#print axioms XSinV.Opt.KActivityKernel.G6_exact_kernel_compat
#print axioms XSinV.Opt.KActivityKernel.G4_exact_kernel
#print axioms XSinV.Opt.KActivityKernel.G4_exact_kernel_compat
#print axioms XSinV.Opt.KActivityKernel.G8_exact_kernel
#print axioms XSinV.Opt.KActivityKernel.G8_exact_kernel_compat
#print axioms XSinV.Opt.KActivityKernel.G1_exact_kernel
#print axioms XSinV.Opt.KActivityKernel.G1_exact_kernel_compat
#print axioms XSinV.Opt.KActivityKernel.G0_exact_kernel
#print axioms XSinV.Opt.KActivityKernel.G0_exact_kernel_typeOf
#print axioms XSinV.Opt.KActivityKernel.G5_exact_kernel
#print axioms XSinV.Opt.KActivityKernel.G9_exact_kernel
#print axioms XSinV.Opt.KActivityKernel.G59_law_kernel
#print axioms XSinV.Opt.K_cover_unconditional_kernelZero
#print axioms XSinV.Opt.K_cover_recovered_unconditional_kernelZero
#print axioms XSinV.Opt.K_cover_preimage_unconditional_kernelZero
#print axioms XSinV.Opt.preimage_subset_K32Results_activityDischarged_kernelZero
#print axioms XSinV.Opt.K32Results_eq_preimage_activityDischarged_kernelZero
#print axioms XSinV.Opt.KActivityKernel.G2_xor_G7_eq_q4
#print axioms XSinV.Opt.KActivityKernel.KActivityLaws_g27_kernel
#print axioms XSinV.Opt.KActivityKernel.G2G7.G2_or_G7_of_q4
#print axioms XSinV.Opt.KActivityKernel.G2G7.G2_implies_q4
#print axioms XSinV.Opt.KActivityKernel.G2G7.G7_implies_q4
#print axioms XSinV.Opt.KActivityLaws_all_kernelZero
#print axioms XSinV.H1_holds_kernel
#print axioms XSinV.S2_eq_step_holds_kernel
#print axioms XSinV.Opt.canonicalA0
#print axioms XSinV.Opt.VPBaseLiteral_iff_shifted_KBaseCorrected
#print axioms XSinV.Opt.K32Results_VPBaseLiteral_eq_preimage
#print axioms XSinV.Opt.K32Results_VPBaseLiteral_eq_preimage_unconditional


open Lean in
#eval show CoreM Unit from do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name := [
    ``XSinV.Opt.K32Results_eq_preimage_KBaseCorrected,
    ``XSinV.Opt.K32Results_eq_preimage_KBaseCorrected_of_activity,
    ``XSinV.Opt.K32Results_eq_preimage_KBaseCorrected_conditional,
    ``XSinV.Opt.preimage_iff_exists_KPredAt_AcceptCircuit_recovered,
    ``XSinV.Opt.K32Results_KBaseCorrected_iff,
    ``XSinV.Opt.K32Results_KBaseCorrected_iff_enumeration,
    ``XSinV.Opt.K32_final_summary,
    ``XSinV.Opt.KBaseEnumerationCoversK_corrected,
    ``XSinV.Opt.KPredAt_exact_card,
    ``XSinV.Opt.KActivityKernel.G6_exact_kernel,
    ``XSinV.Opt.KActivityKernel.G6_exact_kernel_compat,
    ``XSinV.Opt.KActivityKernel.G4_exact_kernel,
    ``XSinV.Opt.KActivityKernel.G4_exact_kernel_compat,
    ``XSinV.Opt.KActivityKernel.G8_exact_kernel,
    ``XSinV.Opt.KActivityKernel.G8_exact_kernel_compat,
    ``XSinV.Opt.KActivityKernel.G1_exact_kernel,
    ``XSinV.Opt.KActivityKernel.G1_exact_kernel_compat,
    ``XSinV.Opt.KActivityKernel.G0_exact_kernel,
    ``XSinV.Opt.KActivityKernel.G0_exact_kernel_typeOf,
    ``XSinV.Opt.KActivityKernel.G5_exact_kernel,
    ``XSinV.Opt.KActivityKernel.G9_exact_kernel,
    ``XSinV.Opt.KActivityKernel.G59_law_kernel,
    ``XSinV.Opt.K_cover_unconditional_kernelZero,
    ``XSinV.Opt.K_cover_recovered_unconditional_kernelZero,
    ``XSinV.Opt.K_cover_preimage_unconditional_kernelZero,
    ``XSinV.Opt.preimage_subset_K32Results_activityDischarged_kernelZero,
    ``XSinV.Opt.K32Results_eq_preimage_activityDischarged_kernelZero,
    ``XSinV.Opt.KActivityKernel.G2_xor_G7_eq_q4,
    ``XSinV.Opt.KActivityKernel.KActivityLaws_g27_kernel,
    ``XSinV.Opt.KActivityKernel.G2G7.G2_or_G7_of_q4,
    ``XSinV.Opt.KActivityKernel.G2G7.G2_implies_q4,
    ``XSinV.Opt.KActivityKernel.G2G7.G7_implies_q4,
    ``XSinV.Opt.KActivityLaws_all_kernelZero,
    ``XSinV.H1_holds_kernel,
    ``XSinV.S2_eq_step_holds_kernel,
    ``XSinV.Opt.canonicalA0,
    ``XSinV.Opt.VPBaseLiteral_iff_shifted_KBaseCorrected,
    ``XSinV.Opt.K32Results_VPBaseLiteral_eq_preimage,
    ``XSinV.Opt.K32Results_VPBaseLiteral_eq_preimage_unconditional,
  ]
  for n in targets do
    let axs ← collectAxioms n
    unless (axs.size == allowed.length && axs.all allowed.contains) do
      throwError "non-standard axiom closure for {n}: {axs.toList}"
  logInfo m!"axiom audit passed: {targets.length} declarations use only {allowed}"
