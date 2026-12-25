import XSinV.Opt.KCoverKernel
import XSinV.Opt.KActivityKernel.AssemblyKernelZero
import XSinV.Opt.FilterRefinement
import XSinV.Circuit.S2Kernel

/-!
# K coverage and K32 exactness with every activity law kernel-only

This is a companion to `XSinV.Opt.KActivityDischarged` and its earlier
companions, without changing those modules.  It substitutes
`KActivityLaws_all_kernelZero`.  Every field of `KActivityLaws` is now
kernel-only, so the unconditional corollaries have no activity native axiom in
their closure.  H1, S2, and canonical A0 remain the kernel-only facts used by
those corollaries.
-/

namespace XSinV.Opt

open XSinV

/-- Every preimage state has an accepted K guess, with all activity laws kernel-only. -/
theorem K_cover_unconditional_kernelZero
    {o : Output} {s : State} (hs : Out s = o) :
    ∃ g : W40, KPredAt o g ∧ AcceptCircuit o g :=
  K_cover_kernelArithmetic KActivityLaws_all_kernelZero hs

/-- Every preimage state is recovered by some K guess, with all activity laws
kernel-only. -/
theorem K_cover_recovered_unconditional_kernelZero
    {o : Output} {s : State} (hs : Out s = o) :
    ∃ g : W40, KPredAt o g ∧ recovered o g = s :=
  K_cover_recovered_kernelArithmetic KActivityLaws_all_kernelZero hs

/-- Preimage form of unconditional K coverage with all activity laws kernel-only. -/
theorem K_cover_preimage_unconditional_kernelZero
    {o : Output} {s : State} (hs : Preimage o s) :
    ∃ g : W40, KPredAt o g ∧ Preimage o (recovered o g) :=
  K_cover_preimage_kernelArithmetic KActivityLaws_all_kernelZero hs

/-- K32 completeness from the abstract enumeration interface, with all activity
laws kernel-only. -/
theorem preimage_subset_K32Results_activityDischarged_kernelZero
    (Ebase : Output → W40 → Prop)
    (hEnum : KBaseEnumerationCoversK Ebase)
    {o : Output} {s : State} (hs : Preimage o s) :
    K32Results Ebase o s :=
  preimage_subset_K32Results Ebase hEnum H1_holds_kernel S2_eq_step_holds_kernel
    canonicalA0 KActivityLaws_all_kernelZero hs

/-- Exact K32 results conditional only on abstract enumeration coverage, with
all activity laws kernel-only. -/
theorem K32Results_eq_preimage_activityDischarged_kernelZero
    (Ebase : Output → W40 → Prop)
    (hEnum : KBaseEnumerationCoversK Ebase) (o : Output) :
    K32Results Ebase o = Preimage o :=
  K32Results_eq_preimage Ebase hEnum H1_holds_kernel S2_eq_step_holds_kernel
    canonicalA0 KActivityLaws_all_kernelZero o

end XSinV.Opt
