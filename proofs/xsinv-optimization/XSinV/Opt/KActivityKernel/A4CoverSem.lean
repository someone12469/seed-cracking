import XSinV.Opt.KActivityKernel.A4Cover
import XSinV.Opt.KActivityKernel.G6ClosureSem

/-!
# Soundness of the atom-4 cover-conditioned closure

Adapts the atom-6 closure soundness proof to the two-wire cover
`{S1_hi[31], S1_hi[48]}`.  Uses the generic linear-combination lemmas from
`G6ClosureSem.lean`.
-/

namespace XSinV.Opt.KActivityKernel

open XSinV

set_option maxRecDepth 1000000

theorem a4PinFact_sem {v v' : Valuation} {g : W40}
    (hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val)
    (hp' : ∀ p ∈ guessPins, v' p.wire = (g ^^^ atom 4).getLsbD p.bit.val)
    {f : ClosureFact} (hf : a4PinFactOK f = true) :
    wireParity (diffVal v v') f.row = f.cons := by
  unfold a4PinFactOK at hf
  cases hg : guessPins[f.aux]? with
  | none => simp [hg] at hf
  | some p =>
      simp only [hg, Bool.and_eq_true, beq_iff_eq] at hf
      obtain ⟨hcons, hrow⟩ := hf
      have hmem : p ∈ guessPins := List.mem_of_getElem? hg
      have hxor : (g ^^^ atom 4).getLsbD p.bit.val =
          (g.getLsbD p.bit.val ^^ (atom 4).getLsbD p.bit.val) :=
        BitVec.getLsbD_xor ..
      rw [hrow, wireParity_bitOfWire]
      unfold diffVal
      rw [hp p hmem, hp' p hmem, hxor, hcons]
      cases g.getLsbD p.bit.val <;> cases (atom 4).getLsbD p.bit.val <;> rfl

theorem a4CoverFact_sem {v v' : Valuation}
    (h31 : v (wire .S1_hi ⟨31, by decide⟩) = v' (wire .S1_hi ⟨31, by decide⟩))
    (h48 : v (wire .S1_hi ⟨48, by decide⟩) = v' (wire .S1_hi ⟨48, by decide⟩))
    {f : ClosureFact} (hf : a4CoverFactOK f = true) :
    wireParity (diffVal v v') f.row = f.cons := by
  unfold a4CoverFactOK at hf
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

theorem a4ValidFact_of_a4ChunkOK {lo hi i : Nat}
    (hc : a4ChunkOK lo hi = true) (hlo : lo ≤ i) (hhi : i < hi)
    (hN : i < a4Facts.length) :
    a4ValidFact a4Facts a4Facts[i] = true := by
  unfold a4ChunkOK at hc
  rw [List.all_eq_true] at hc
  have h := hc (i - lo) (List.mem_range.mpr (by omega))
  have h1 : lo + (i - lo) = i := by omega
  rw [h1] at h
  rw [List.getElem?_eq_getElem hN] at h
  simpa using h

theorem a4All_valid : a4Facts.all (a4ValidFact a4Facts) = true := by
  rw [List.all_eq_true]
  intro f hf
  rw [List.mem_iff_getElem] at hf
  rcases hf with ⟨i, hi, rfl⟩
  have hlen : a4Facts.length = 660 := by decide
  have hi660 : i < 660 := by rw [← hlen]; exact hi
  by_cases h1 : i < 100
  · exact a4ValidFact_of_a4ChunkOK a4Chunk0 (by omega) h1 hi
  · by_cases h2 : i < 200
    · exact a4ValidFact_of_a4ChunkOK a4Chunk1 (by omega) h2 hi
    · by_cases h3 : i < 300
      · exact a4ValidFact_of_a4ChunkOK a4Chunk2 (by omega) h3 hi
      · by_cases h4 : i < 400
        · exact a4ValidFact_of_a4ChunkOK a4Chunk3 (by omega) h4 hi
        · by_cases h5 : i < 500
          · exact a4ValidFact_of_a4ChunkOK a4Chunk4 (by omega) h5 hi
          · by_cases h6 : i < 600
            · exact a4ValidFact_of_a4ChunkOK a4Chunk5 (by omega) h6 hi
            · exact a4ValidFact_of_a4ChunkOK a4Chunk6 (by omega) hi660 hi

/-! ## One-fact semantics -/


theorem a4_facts_hold (v v' : Valuation) (g : W40)
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    (hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v')
    (hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val)
    (hp' : ∀ p ∈ guessPins, v' p.wire = (g ^^^ atom 4).getLsbD p.bit.val)
    (ho1 : ∀ i : Fin 64, v (wire .S1_out i) = v' (wire .S1_out i))
    (ho2 : ∀ i : Fin 64, v (wire .S2_out i) = v' (wire .S2_out i))
    (h31 : v (wire .S1_hi ⟨31, by decide⟩) = v' (wire .S1_hi ⟨31, by decide⟩))
    (h48 : v (wire .S1_hi ⟨48, by decide⟩) = v' (wire .S1_hi ⟨48, by decide⟩)) :
    ∀ i (hi : i < a4Facts.length),
      wireParity (diffVal v v') a4Facts[i].row = a4Facts[i].cons := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    let f := a4Facts[i]
    have hfi : a4ValidFact a4Facts f = true := by
      have h := (List.all_eq_true.mp a4All_valid) (a4Facts[i])
        (List.mem_iff_getElem.mpr ⟨i, hi, rfl⟩)
      exact h
    change wireParity (diffVal v v') f.row = f.cons
    have hfival : a4ValidFact a4Facts f = true := hfi
    unfold a4ValidFact at hfival
    by_cases h0 : f.tag = 0
    · have hg : gateFactOK f = true := by simpa [h0] using hfival
      exact gateFact_sem hv hv' hg
    · by_cases h1 : f.tag = 1
      · have hg : outFactOK f = true := by simpa [h0, h1] using hfival
        exact outFact_sem ho1 ho2 hg
      · by_cases h2 : f.tag = 2
        · have hg : a4PinFactOK f = true := by simpa [h0, h1, h2] using hfival
          exact a4PinFact_sem hp hp' hg
        · by_cases h3 : f.tag = 3
          · have hg : a4CoverFactOK f = true := by simpa [h0, h1, h2, h3] using hfival
            exact a4CoverFact_sem h31 h48 hg
          · by_cases h4 : f.tag = 4
            · have hprop : propFactOK a4Facts f = true := by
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
                    have hord := a4OrderCheck_true
                    unfold a4OrderCheck at hord
                    rw [List.all_eq_true] at hord
                    have hordi := hord i (List.mem_range.mpr hi)
                    have hgeti : a4Facts[i]? = some f := List.getElem?_eq_getElem hi
                    rw [hgeti] at hordi
                    simp only [Bool.and_eq_true] at hordi
                    obtain ⟨⟨hs0, hs1⟩, hs2⟩ := hordi
                    have hb0 : ∀ j ∈ f.s0, j < i :=
                      fun j hj => by simpa using (List.all_eq_true.mp hs0 j hj)
                    have hb1 : ∀ j ∈ f.s1, j < i :=
                      fun j hj => by simpa using (List.all_eq_true.mp hs1 j hj)
                    have hb2 : ∀ j ∈ f.s2, j < i :=
                      fun j hj => by simpa using (List.all_eq_true.mp hs2 j hj)
                    have hr0 : ∀ j (hj : j < a4Facts.length), j ∈ f.s0 →
                        wireParity (diffVal v v') a4Facts[j].row = a4Facts[j].cons := by
                      intro j hj hmem
                      exact ih j (hb0 j hmem) (by omega)
                    have hr1 : ∀ j (hj : j < a4Facts.length), j ∈ f.s1 →
                        wireParity (diffVal v v') a4Facts[j].row = a4Facts[j].cons := by
                      intro j hj hmem
                      exact ih j (hb1 j hmem) (by omega)
                    have hr2 : ∀ j (hj : j < a4Facts.length), j ∈ f.s2 →
                        wireParity (diffVal v v') a4Facts[j].row = a4Facts[j].cons := by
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
                        have hda := supAny_sound (diffVal v v') a4Facts f.s0 f.s1 f.s2
                          (bitOfWire a) hA hr0 hr1 hr2
                        have hdb := supAny_sound (diffVal v v') a4Facts f.s0 f.s1 f.s2
                          (bitOfWire b) hB hr0 hr1 hr2
                        have hdc := supAny_sound (diffVal v v') a4Facts f.s0 f.s1 f.s2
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
                        have hda := supAny_sound (diffVal v v') a4Facts f.s0 f.s1 f.s2
                          (bitOfWire a) hA hr0 hr1 hr2
                        have hdb := supAny_sound (diffVal v v') a4Facts f.s0 f.s1 f.s2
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


theorem a4_state_eq (v v' : Valuation) (g : W40)
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    (hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v')
    (hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val)
    (hp' : ∀ p ∈ guessPins, v' p.wire = (g ^^^ atom 4).getLsbD p.bit.val)
    (ho1 : ∀ i : Fin 64, v (wire .S1_out i) = v' (wire .S1_out i))
    (ho2 : ∀ i : Fin 64, v (wire .S2_out i) = v' (wire .S2_out i))
    (h31 : v (wire .S1_hi ⟨31, by decide⟩) = v' (wire .S1_hi ⟨31, by decide⟩))
    (h48 : v (wire .S1_hi ⟨48, by decide⟩) = v' (wire .S1_hi ⟨48, by decide⟩)) :
    (∀ i : Fin 64, v (wire .S1_lo i) = v' (wire .S1_lo i)) ∧
    (∀ i : Fin 64, v (wire .S1_hi i) = v' (wire .S1_hi i)) := by
  have hmain := a4_facts_hold v v' g hv hv' hp hp' ho1 ho2 h31 h48
  have hst := a4StateCheck_true
  unfold a4StateCheck at hst
  rw [Bool.and_eq_true] at hst
  obtain ⟨hlen, hall⟩ := hst
  rw [List.all_eq_true] at hall
  constructor
  · intro j
    have hsup := hall ⟨j.val, by omega⟩ (List.mem_finRange _)
    have hpar : wireParity (diffVal v v') (bitOfWire (wire .S1_lo j)) = false := by
      have h := supOK_sound (diffVal v v') a4Facts (a4StateSupports.getD j.val [])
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
      have h := supOK_sound (diffVal v v') a4Facts (a4StateSupports.getD (64 + j.val) [])
        (bitOfWire (stateWireAt (64 + j.val) (by omega))) false hsup
        (fun k hk _ => hmain k hk)
      have hsw : stateWireAt (64 + j.val) (by omega) = wire .S1_hi j := by
        unfold stateWireAt
        have hlt : ¬ (64 + j.val < 64) := by omega
        simp [hlt]
      simpa [hsw] using h
    exact eq_of_wireParity_bitOfWire_false hpar


end XSinV.Opt.KActivityKernel
