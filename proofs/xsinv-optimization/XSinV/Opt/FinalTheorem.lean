import XSinV.Opt.KActivityDischargedKernelZero
import XSinV.Opt.KEnumInterface
import XSinV.Opt.KEnumFinal

/-!
# Final corrected-enumeration K32 theorem

This module instantiates the abstract K32 refinement with the concrete corrected
K enumeration.  The outer-loop base predicate is `KBaseCorrected`, with lane
zero in `enumFixed`, **not** the literal unshifted VP-table image: the latter
is a type-dependent shift of `KPredAt` and has the formal counterexample
`vp_table_literal_mismatch` in `KEnumFinal`.

The fully discharged equality below uses `KActivityLaws_all_kernelZero` and the
kernel-checked H1, canonical-A0, and S2 facts.  Every activity field is
kernel-only, so the theorem's axiom closure is exactly Lean's standard three
axioms.  A version retaining the activity-law family as a hypothesis also has
only the standard axioms and exposes the kernel-only circuit/arithmetic part
separately.
-/

namespace XSinV.Opt

open XSinV

/-! ## K32 exactness, conditional and discharged -/

/-- Fully abstract conditional form, retaining all four original interfaces. -/
theorem K32Results_eq_preimage_KBaseCorrected_conditional
    (hH1 : H1) (hS2 : S2_eq_step) (hA0 : CanonicalA0)
    (hAct : ∀ o : Output, KActivityLaws o) (o : Output) :
    K32Results KBaseCorrected o = Preimage o :=
  K32Results_eq_preimage KBaseCorrected KBaseEnumerationCoversK_corrected
    hH1 hS2 hA0 hAct o

/-- K32 exactness for the corrected enumeration with only the activity-law
family left as a hypothesis.  H1, canonical A0, and S2 are the kernel-only
theorems, so this version has no non-standard axiom in its closure. -/
theorem K32Results_eq_preimage_KBaseCorrected_of_activity
    (hAct : ∀ o : Output, KActivityLaws o) (o : Output) :
    K32Results KBaseCorrected o = Preimage o :=
  K32Results_eq_preimage KBaseCorrected KBaseEnumerationCoversK_corrected
    H1_holds_kernel S2_eq_step_holds_kernel canonicalA0 hAct o

/-- **Main theorem.** Exactness of the optimized default K32 result relation
after instantiating the corrected K enumeration, the generated circuit/filter
refinement, kernel H1/A0/S2, and the discharged activity laws. -/
theorem K32Results_eq_preimage_KBaseCorrected (o : Output) :
    K32Results KBaseCorrected o = Preimage o :=
  K32Results_eq_preimage_activityDischarged_kernelZero KBaseCorrected
    KBaseEnumerationCoversK_corrected o

/-! ## Preimage/K-cover and concrete-enumeration characterizations -/

/-- A state is a two-output preimage exactly when some K guess is accepted by
the circuit and recovers that state.  The forward direction is the unconditional
K-cover theorem; the reverse direction is the definition of acceptance. -/
theorem preimage_iff_exists_KPredAt_AcceptCircuit_recovered
    (o : Output) (s : State) :
    Preimage o s ↔
      ∃ g : W40, KPredAt o g ∧ AcceptCircuit o g ∧ recovered o g = s := by
  constructor
  · intro hs
    obtain ⟨g, hK, hrec⟩ := K_cover_recovered_unconditional_kernelZero hs
    refine ⟨g, hK, ?_, hrec⟩
    unfold AcceptCircuit
    rw [hrec]
    exact hs
  · rintro ⟨g, _hK, hacc, hrec⟩
    unfold Preimage
    rw [← hrec]
    exact hacc

/-- Membership in the corrected K32 result relation, expressed through K
guesses and the exact accepting-state predicate. -/
theorem K32Results_KBaseCorrected_iff (o : Output) (s : State) :
    K32Results KBaseCorrected o s ↔
      ∃ g : W40, KPredAt o g ∧ AcceptCircuit o g ∧ recovered o g = s := by
  rw [K32Results_eq_preimage_KBaseCorrected o]
  exact preimage_iff_exists_KPredAt_AcceptCircuit_recovered o s

/-- The same result relation with the outer-loop and lane witnesses written
explicitly as `enumFixed o t xb 0 z` and its lane-`k` offset. -/
theorem K32Results_KBaseCorrected_iff_enumeration
    (o : Output) (s : State) :
    K32Results KBaseCorrected o s ↔
      ∃ (t : KType) (xb : Nat) (z : Z10) (k : Fin 512),
        xb < 32768 ∧ KPred t z = true ∧
          k32Filter o (enumFixed o t xb 0 z) = true ∧
          AcceptCircuit o (enumFixed o t xb k.val z) ∧
          recovered o (enumFixed o t xb k.val z) = s := by
  constructor
  · rintro ⟨gbase, ⟨t, xb, z, hxb, hK, rfl⟩, hfilter, k, hacc, hrec⟩
    refine ⟨t, xb, z, k, hxb, hK, hfilter, ?_, ?_⟩
    · rw [enumFixed_lane_eq o t xb z k]
      exact hacc
    · rw [enumFixed_lane_eq o t xb z k]
      exact hrec
  · rintro ⟨t, xb, z, k, hxb, hK, hfilter, hacc, hrec⟩
    refine ⟨enumFixed o t xb 0 z, ⟨t, xb, z, hxb, hK, rfl⟩,
      hfilter, k, ?_, ?_⟩
    · rw [← enumFixed_lane_eq o t xb z k]
      exact hacc
    · rw [← enumFixed_lane_eq o t xb z k]
      exact hrec

/-! ## Packaged headline facts -/

/-- Package the corrected enumeration coverage, the final K32 equality, and the
exact cardinality of the corrected K predicate set. -/
theorem K32_final_summary (o : Output) :
    KBaseEnumerationCoversK KBaseCorrected ∧
      K32Results KBaseCorrected o = Preimage o ∧
      ExactCard (KPredAt o) 231928233984 :=
  ⟨KBaseEnumerationCoversK_corrected,
    ⟨K32Results_eq_preimage_KBaseCorrected o, KPredAt_exact_card o⟩⟩

end XSinV.Opt
