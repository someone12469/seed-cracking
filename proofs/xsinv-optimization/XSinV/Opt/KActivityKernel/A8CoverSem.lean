import XSinV.Opt.KActivityKernel.A8Cover
import XSinV.Opt.KActivityKernel.G6ClosureSem

/-!
# Soundness of the atom-4 cover-conditioned closure

Adapts the atom-6 closure soundness proof to the two-wire cover
`{S1_lo[33], S1_hi[32]}`.  Uses the generic linear-combination lemmas from
`G6ClosureSem.lean`.
-/

namespace XSinV.Opt.KActivityKernel

open XSinV

set_option maxRecDepth 1000000

theorem a8PinFact_sem {v v' : Valuation} {g : W40}
    (hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val)
    (hp' : ∀ p ∈ guessPins, v' p.wire = (g ^^^ atom 8).getLsbD p.bit.val)
    {f : ClosureFact} (hf : a8PinFactOK f = true) :
    wireParity (diffVal v v') f.row = f.cons := by
  unfold a8PinFactOK at hf
  cases hg : guessPins[f.aux]? with
  | none => simp [hg] at hf
  | some p =>
      simp only [hg, Bool.and_eq_true, beq_iff_eq] at hf
      obtain ⟨hcons, hrow⟩ := hf
      have hmem : p ∈ guessPins := List.mem_of_getElem? hg
      have hxor : (g ^^^ atom 8).getLsbD p.bit.val =
          (g.getLsbD p.bit.val ^^ (atom 8).getLsbD p.bit.val) :=
        BitVec.getLsbD_xor ..
      rw [hrow, wireParity_bitOfWire]
      unfold diffVal
      rw [hp p hmem, hp' p hmem, hxor, hcons]
      cases g.getLsbD p.bit.val <;> cases (atom 8).getLsbD p.bit.val <;> rfl

theorem a8CoverFact_sem {v v' : Valuation}
    (h31 : v (wire .S1_lo ⟨33, by decide⟩) = v' (wire .S1_lo ⟨33, by decide⟩))
    (h48 : v (wire .S1_hi ⟨32, by decide⟩) = v' (wire .S1_hi ⟨32, by decide⟩))
    {f : ClosureFact} (hf : a8CoverFactOK f = true) :
    wireParity (diffVal v v') f.row = f.cons := by
  unfold a8CoverFactOK at hf
  rw [Bool.and_eq_true] at hf
  obtain ⟨hcf, hrow⟩ := hf
  have hcons : f.cons = false := by simpa using hcf
  simp only [Bool.or_eq_true, beq_iff_eq] at hrow
  rcases hrow with hrow | hrow
  · rw [hrow, hcons, wireParity_bitOfWire]
    unfold diffVal
    rw [h31]
    simp
  · rw [hrow, hcons, wireParity_bitOfWire]
    unfold diffVal
    rw [h48]
    simp

theorem a8ValidFact_of_a8ChunkOK {lo hi i : Nat}
    (hc : a8ChunkOK lo hi = true) (hlo : lo ≤ i) (hhi : i < hi)
    (hN : i < a8Facts.length) :
    a8ValidFact a8Facts a8Facts[i] = true := by
  unfold a8ChunkOK at hc
  rw [List.all_eq_true] at hc
  have h := hc (i - lo) (List.mem_range.mpr (by omega))
  have h1 : lo + (i - lo) = i := by omega
  rw [h1] at h
  rw [List.getElem?_eq_getElem hN] at h
  simpa using h

theorem a8All_valid : a8Facts.all (a8ValidFact a8Facts) = true := by
  rw [List.all_eq_true]
  intro f hf
  rw [List.mem_iff_getElem] at hf
  rcases hf with ⟨i, hi, rfl⟩
  have hlen : a8Facts.length = 657 := by decide
  have hi657 : i < 657 := by rw [← hlen]; exact hi
  by_cases h1 : i < 100
  · exact a8ValidFact_of_a8ChunkOK a8Chunk0 (by omega) h1 hi
  · by_cases h2 : i < 200
    · exact a8ValidFact_of_a8ChunkOK a8Chunk1 (by omega) h2 hi
    · by_cases h3 : i < 300
      · exact a8ValidFact_of_a8ChunkOK a8Chunk2 (by omega) h3 hi
      · by_cases h4 : i < 400
        · exact a8ValidFact_of_a8ChunkOK a8Chunk3 (by omega) h4 hi
        · by_cases h5 : i < 500
          · exact a8ValidFact_of_a8ChunkOK a8Chunk4 (by omega) h5 hi
          · by_cases h6 : i < 600
            · exact a8ValidFact_of_a8ChunkOK a8Chunk5 (by omega) h6 hi
            · exact a8ValidFact_of_a8ChunkOK a8Chunk6 (by omega) hi657 hi

/-! ## One-fact semantics -/


theorem a8_facts_hold (v v' : Valuation) (g : W40)
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    (hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v')
    (hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val)
    (hp' : ∀ p ∈ guessPins, v' p.wire = (g ^^^ atom 8).getLsbD p.bit.val)
    (ho1 : ∀ i : Fin 64, v (wire .S1_out i) = v' (wire .S1_out i))
    (ho2 : ∀ i : Fin 64, v (wire .S2_out i) = v' (wire .S2_out i))
    (h31 : v (wire .S1_lo ⟨33, by decide⟩) = v' (wire .S1_lo ⟨33, by decide⟩))
    (h48 : v (wire .S1_hi ⟨32, by decide⟩) = v' (wire .S1_hi ⟨32, by decide⟩)) :
    ∀ i (hi : i < a8Facts.length),
      wireParity (diffVal v v') a8Facts[i].row = a8Facts[i].cons := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    let f := a8Facts[i]
    have hfi : a8ValidFact a8Facts f = true := by
      have h := (List.all_eq_true.mp a8All_valid) (a8Facts[i])
        (List.mem_iff_getElem.mpr ⟨i, hi, rfl⟩)
      exact h
    change wireParity (diffVal v v') f.row = f.cons
    have hfival : a8ValidFact a8Facts f = true := hfi
    unfold a8ValidFact at hfival
    by_cases h0 : f.tag = 0
    · have hg : gateFactOK f = true := by simpa [h0] using hfival
      exact gateFact_sem hv hv' hg
    · by_cases h1 : f.tag = 1
      · have hg : outFactOK f = true := by simpa [h0, h1] using hfival
        exact outFact_sem ho1 ho2 hg
      · by_cases h2 : f.tag = 2
        · have hg : a8PinFactOK f = true := by simpa [h0, h1, h2] using hfival
          exact a8PinFact_sem hp hp' hg
        · by_cases h3 : f.tag = 3
          · have hg : a8CoverFactOK f = true := by simpa [h0, h1, h2, h3] using hfival
            exact a8CoverFact_sem h31 h48 hg
          · by_cases h4 : f.tag = 4
            · have hprop : propFactOK a8Facts f = true := by
                simpa [h0, h1, h2, h3, h4] using hfival
              unfold propFactOK at hprop
              cases hconsf : f.cons with
              | true => simp [hconsf] at hprop
              | false =>
                simp only [hconsf, Bool.false_eq_true, if_false] at hprop
                cases hget : CutsetCircuit[f.aux]? with
                | none => simp [hget] at hprop
                | some gt =>
                    simp only [hget] at hprop
                    have hord := a8OrderCheck_true
                    unfold a8OrderCheck at hord
                    rw [List.all_eq_true] at hord
                    have hordi := hord i (List.mem_range.mpr hi)
                    have hgeti : a8Facts[i]? = some f := List.getElem?_eq_getElem hi
                    rw [hgeti] at hordi
                    simp only [Bool.and_eq_true] at hordi
                    obtain ⟨⟨hs0, hs1⟩, hs2⟩ := hordi
                    have hb0 : ∀ j ∈ f.s0, j < i :=
                      fun j hj => by simpa using (List.all_eq_true.mp hs0 j hj)
                    have hb1 : ∀ j ∈ f.s1, j < i :=
                      fun j hj => by simpa using (List.all_eq_true.mp hs1 j hj)
                    have hb2 : ∀ j ∈ f.s2, j < i :=
                      fun j hj => by simpa using (List.all_eq_true.mp hs2 j hj)
                    have hr0 : ∀ j (hj : j < a8Facts.length), j ∈ f.s0 →
                        wireParity (diffVal v v') a8Facts[j].row = a8Facts[j].cons := by
                      intro j hj hmem
                      exact ih j (hb0 j hmem) (by omega)
                    have hr1 : ∀ j (hj : j < a8Facts.length), j ∈ f.s1 →
                        wireParity (diffVal v v') a8Facts[j].row = a8Facts[j].cons := by
                      intro j hj hmem
                      exact ih j (hb1 j hmem) (by omega)
                    have hr2 : ∀ j (hj : j < a8Facts.length), j ∈ f.s2 →
                        wireParity (diffVal v v') a8Facts[j].row = a8Facts[j].cons := by
                      intro j hj hmem
                      exact ih j (hb2 j hmem) (by omega)
                    have hgh : gt ∈ CutsetCircuit := List.mem_of_getElem? hget
                    cases hop : gt.op with
                    | xor xs => simp [hop] at hprop
                    | copy x => simp [hop] at hprop
                    | maj a b c =>
                        rw [hop] at hprop
                        rw [Bool.and_eq_true] at hprop
                        obtain ⟨hrow, hrest⟩ := hprop
                        rw [beq_iff_eq] at hrow
                        rw [Bool.and_eq_true] at hrest
                        obtain ⟨hAB, hC⟩ := hrest
                        rw [Bool.and_eq_true] at hAB
                        obtain ⟨hA, hB⟩ := hAB
                        have hda := supAny_sound (diffVal v v') a8Facts f.s0 f.s1 f.s2
                          (bitOfWire a) hA hr0 hr1 hr2
                        have hdb := supAny_sound (diffVal v v') a8Facts f.s0 f.s1 f.s2
                          (bitOfWire b) hB hr0 hr1 hr2
                        have hdc := supAny_sound (diffVal v v') a8Facts f.s0 f.s1 f.s2
                          (bitOfWire c) hC hr0 hr1 hr2
                        have hva : v a = v' a := eq_of_wireParity_bitOfWire_false hda
                        have hvb : v b = v' b := eq_of_wireParity_bitOfWire_false hdb
                        have hvc : v c = v' c := eq_of_wireParity_bitOfWire_false hdc
                        have hvgl : v gt.lhs = v' gt.lhs := by
                          rw [hv gt hgh, hv' gt hgh, hop]
                          simp [GateOp.eval, hva, hvb, hvc]
                        rw [hrow]
                        rw [wireParity_bitOfWire]
                        unfold diffVal
                        rw [hvgl]
                        simp
                    | band a b =>
                        rw [hop] at hprop
                        rw [Bool.and_eq_true] at hprop
                        obtain ⟨hrow, hrest⟩ := hprop
                        rw [beq_iff_eq] at hrow
                        rw [Bool.and_eq_true] at hrest
                        obtain ⟨hA, hB⟩ := hrest
                        have hda := supAny_sound (diffVal v v') a8Facts f.s0 f.s1 f.s2
                          (bitOfWire a) hA hr0 hr1 hr2
                        have hdb := supAny_sound (diffVal v v') a8Facts f.s0 f.s1 f.s2
                          (bitOfWire b) hB hr0 hr1 hr2
                        have hva : v a = v' a := eq_of_wireParity_bitOfWire_false hda
                        have hvb : v b = v' b := eq_of_wireParity_bitOfWire_false hdb
                        have hvgl : v gt.lhs = v' gt.lhs := by
                          rw [hv gt hgh, hv' gt hgh, hop]
                          simp [GateOp.eval, hva, hvb]
                        rw [hrow]
                        rw [wireParity_bitOfWire]
                        unfold diffVal
                        rw [hvgl]
                        simp
            · simp [h0, h1, h2, h3, h4] at hfival

/-! ## State equality and the G6 cover-bit statement -/


theorem a8_state_eq (v v' : Valuation) (g : W40)
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    (hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v')
    (hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val)
    (hp' : ∀ p ∈ guessPins, v' p.wire = (g ^^^ atom 8).getLsbD p.bit.val)
    (ho1 : ∀ i : Fin 64, v (wire .S1_out i) = v' (wire .S1_out i))
    (ho2 : ∀ i : Fin 64, v (wire .S2_out i) = v' (wire .S2_out i))
    (h31 : v (wire .S1_lo ⟨33, by decide⟩) = v' (wire .S1_lo ⟨33, by decide⟩))
    (h48 : v (wire .S1_hi ⟨32, by decide⟩) = v' (wire .S1_hi ⟨32, by decide⟩)) :
    (∀ i : Fin 64, v (wire .S1_lo i) = v' (wire .S1_lo i)) ∧
    (∀ i : Fin 64, v (wire .S1_hi i) = v' (wire .S1_hi i)) := by
  have hmain := a8_facts_hold v v' g hv hv' hp hp' ho1 ho2 h31 h48
  have hst := a8StateCheck_true
  unfold a8StateCheck at hst
  rw [Bool.and_eq_true] at hst
  obtain ⟨hlen, hall⟩ := hst
  rw [List.all_eq_true] at hall
  constructor
  · intro j
    have hsup := hall ⟨j.val, by omega⟩ (List.mem_finRange _)
    have hpar : wireParity (diffVal v v') (bitOfWire (wire .S1_lo j)) = false := by
      have h := supOK_sound (diffVal v v') a8Facts (a8StateSupports.getD j.val [])
        (bitOfWire (stateWireAt j.val (by omega))) false hsup
        (fun k hk _ => hmain k hk)
      have hsw : stateWireAt j.val (by omega) = wire .S1_lo j := by
        unfold stateWireAt
        simp [j.isLt]
      simpa [hsw] using h
    exact eq_of_wireParity_bitOfWire_false hpar
  · intro j
    have hsup := hall ⟨64 + j.val, by omega⟩ (List.mem_finRange _)
    have hpar : wireParity (diffVal v v') (bitOfWire (wire .S1_hi j)) = false := by
      have h := supOK_sound (diffVal v v') a8Facts (a8StateSupports.getD (64 + j.val) [])
        (bitOfWire (stateWireAt (64 + j.val) (by omega))) false hsup
        (fun k hk _ => hmain k hk)
      have hsw : stateWireAt (64 + j.val) (by omega) = wire .S1_hi j := by
        unfold stateWireAt
        have hlt : ¬ (64 + j.val < 64) := by omega
        simp [hlt]
      simpa [hsw] using h
    exact eq_of_wireParity_bitOfWire_false hpar


end XSinV.Opt.KActivityKernel
