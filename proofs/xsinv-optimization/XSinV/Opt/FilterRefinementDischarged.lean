import XSinV.Opt.FilterRefinement
import XSinV.Circuit.S2Kernel

/-!
# Discharge H1 and the kernel-only S2 law for the filter theorem

This thin corollary substitutes the existing `H1_holds` (M1 native checker)
and the kernel-only `S2_eq_step_holds_kernel` (GF(2) row certificates).  It
therefore inherits only the existing H1 `bv_decide` native axiom; it adds no
new native axiom of its own.

The remaining explicit interface is the concrete K enumeration coverage
predicate `KBaseEnumerationCoversK` (the VP table/block/delta mapping is not
assumed to equal raw `KPredAt`; the user of this theorem must instantiate the
corrected enumeration coverage statement).
-/

namespace XSinV.Opt

open XSinV

theorem out2_no_false_negative_unconditional {o : Output} {g : W40}
    (hacc : AcceptCircuit o g) : out2FullBool o g = true :=
  out2_no_false_negative S2_eq_step_holds_kernel hacc

theorem preimage_subset_K32Results_unconditional
    (Ebase : Output → W40 → Prop)
    (hEnum : KBaseEnumerationCoversK Ebase)
    (hA0 : CanonicalA0) (hAct : ∀ o, KActivityLaws o)
    {o : Output} {s : State} (hs : Preimage o s) :
    K32Results Ebase o s :=
  preimage_subset_K32Results Ebase hEnum H1_holds S2_eq_step_holds_kernel hA0 hAct hs

theorem K32Results_eq_preimage_unconditional
    (Ebase : Output → W40 → Prop)
    (hEnum : KBaseEnumerationCoversK Ebase)
    (hA0 : CanonicalA0) (hAct : ∀ o, KActivityLaws o) (o : Output) :
    K32Results Ebase o = Preimage o :=
  K32Results_eq_preimage Ebase hEnum H1_holds S2_eq_step_holds_kernel hA0 hAct o

end XSinV.Opt
