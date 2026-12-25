import XSinV.Opt.KActivityKernel.A8CoverSem
import XSinV.Opt.KActivityKernel.A8FreeData
import XSinV.Opt.KActivityKernel.A8ExactKernelAux

namespace XSinV.Opt.KActivityKernel

open XSinV

set_option maxRecDepth 1000000

theorem a8FreeValid : a8FreeFacts.all (a8ValidFact a8FreeFacts) = true := by decide
theorem a8FreeNoCover : a8FreeFacts.all (fun f => f.tag != 3) = true := by decide

def a8FreeOrderCheck : Bool :=
  (List.range a8FreeFacts.length).all (fun i =>
    match a8FreeFacts[i]? with
    | none => false
    | some f =>
        f.s0.all (fun j => j < i) && f.s1.all (fun j => j < i) &&
          f.s2.all (fun j => j < i))

theorem a8FreeOrderOK_true : a8FreeOrderCheck = true := by decide

theorem a8Free_facts_hold (v v' : Valuation) (g : W40)
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    (hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v')
    (hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val)
    (hp' : ∀ p ∈ guessPins, v' p.wire = (g ^^^ atom 8).getLsbD p.bit.val)
    (ho1 : ∀ i : Fin 64, v (wire .S1_out i) = v' (wire .S1_out i))
    (ho2 : ∀ i : Fin 64, v (wire .S2_out i) = v' (wire .S2_out i)) :
    ∀ i (hi : i < a8FreeFacts.length),
      wireParity (diffVal v v') a8FreeFacts[i].row = a8FreeFacts[i].cons := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    let f := a8FreeFacts[i]
    have hfi : a8ValidFact a8FreeFacts f = true := by
      have h := (List.all_eq_true.mp a8FreeValid) (a8FreeFacts[i])
        (List.mem_iff_getElem.mpr ⟨i, hi, rfl⟩)
      exact h
    change wireParity (diffVal v v') f.row = f.cons
    have hfival : a8ValidFact a8FreeFacts f = true := hfi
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
          · exfalso
            have hmem : f ∈ a8FreeFacts := by
              change a8FreeFacts[i] ∈ a8FreeFacts
              exact List.mem_iff_getElem.mpr ⟨i, hi, rfl⟩
            have hnc := (List.all_eq_true.mp a8FreeNoCover) f hmem
            simp [h3] at hnc
          · by_cases h4 : f.tag = 4
            · have hprop : propFactOK a8FreeFacts f = true := by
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
                    have hord := a8FreeOrderOK_true
                    unfold a8FreeOrderCheck at hord
                    rw [List.all_eq_true] at hord
                    have hordi := hord i (List.mem_range.mpr hi)
                    have hgeti : a8FreeFacts[i]? = some f := List.getElem?_eq_getElem hi
                    rw [hgeti] at hordi
                    simp only [Bool.and_eq_true] at hordi
                    obtain ⟨⟨hs0, hs1⟩, hs2⟩ := hordi
                    have hb0 : ∀ j ∈ f.s0, j < i :=
                      fun j hj => by simpa using (List.all_eq_true.mp hs0 j hj)
                    have hb1 : ∀ j ∈ f.s1, j < i :=
                      fun j hj => by simpa using (List.all_eq_true.mp hs1 j hj)
                    have hb2 : ∀ j ∈ f.s2, j < i :=
                      fun j hj => by simpa using (List.all_eq_true.mp hs2 j hj)
                    have hr0 : ∀ j (hj : j < a8FreeFacts.length), j ∈ f.s0 →
                        wireParity (diffVal v v') a8FreeFacts[j].row = a8FreeFacts[j].cons := by
                      intro j hj hmem
                      exact ih j (hb0 j hmem) (by omega)
                    have hr1 : ∀ j (hj : j < a8FreeFacts.length), j ∈ f.s1 →
                        wireParity (diffVal v v') a8FreeFacts[j].row = a8FreeFacts[j].cons := by
                      intro j hj hmem
                      exact ih j (hb1 j hmem) (by omega)
                    have hr2 : ∀ j (hj : j < a8FreeFacts.length), j ∈ f.s2 →
                        wireParity (diffVal v v') a8FreeFacts[j].row = a8FreeFacts[j].cons := by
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
                        have hda := supAny_sound (diffVal v v') a8FreeFacts f.s0 f.s1 f.s2
                          (bitOfWire a) hA hr0 hr1 hr2
                        have hdb := supAny_sound (diffVal v v') a8FreeFacts f.s0 f.s1 f.s2
                          (bitOfWire b) hB hr0 hr1 hr2
                        have hdc := supAny_sound (diffVal v v') a8FreeFacts f.s0 f.s1 f.s2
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
                        have hda := supAny_sound (diffVal v v') a8FreeFacts f.s0 f.s1 f.s2
                          (bitOfWire a) hA hr0 hr1 hr2
                        have hdb := supAny_sound (diffVal v v') a8FreeFacts f.s0 f.s1 f.s2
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




/-! ## Target support checks from the 51-fact closure certificate -/

theorem g8SupCa12OK :
    supOK a8FreeFacts g8SupCa12 (bitOfWire (wire .S1_ca ⟨12, by decide⟩)) true = true := by
  decide
theorem g8SupIs13OK :
    supOK a8FreeFacts g8SupIs13 (bitOfWire (wire .S1_is ⟨13, by decide⟩)) true = true := by
  decide
theorem g8SupIs14OK :
    supOK a8FreeFacts g8SupIs14 (bitOfWire (wire .S1_is ⟨14, by decide⟩)) true = true := by
  decide
theorem g8SupCb29OK :
    supOK a8FreeFacts g8SupCb29 (bitOfWire (wire .S1_cb ⟨29, by decide⟩)) true = true := by
  decide
theorem g8SupLo30OK :
    supOK a8FreeFacts g8SupLo30 (bitOfWire (wire .S1_lo ⟨30, by decide⟩)) false = true := by
  decide
theorem g8SupCa14OK :
    supOK a8FreeFacts g8SupCa14 (bitOfWire (wire .S1_ca ⟨14, by decide⟩)) false = true := by
  decide
theorem g8SupIs15OK :
    supOK a8FreeFacts g8SupIs15 (bitOfWire (wire .S1_is ⟨15, by decide⟩)) false = true := by
  decide
theorem g8SupS2Ca15OK :
    supOK a8FreeFacts g8SupS2Ca15 (bitOfWire (wire .S2_ca ⟨15, by decide⟩)) false = true := by
  decide
theorem g8SupS2Cb32OK :
    supOK a8FreeFacts g8SupS2Cb32 (bitOfWire (wire .S2_cb ⟨32, by decide⟩)) false = true := by
  decide
theorem g8SupS2Cb16OK :
    supOK a8FreeFacts g8SupS2Cb16 (bitOfWire (wire .S2_cb ⟨16, by decide⟩)) false = true := by
  decide
theorem g8SupOut31OK :
    supOK a8FreeFacts g8SupOut31 (bitOfWire (wire .S1_out ⟨31, by decide⟩)) false = true := by
  decide
theorem g8SupOut32OK :
    supOK a8FreeFacts g8SupOut32 (bitOfWire (wire .S1_out ⟨32, by decide⟩)) false = true := by
  decide
theorem g8SupOut33OK :
    supOK a8FreeFacts g8SupOut33 (bitOfWire (wire .S1_out ⟨33, by decide⟩)) false = true := by
  decide
theorem g8SupS2Out33OK :
    supOK a8FreeFacts g8SupS2Out33 (bitOfWire (wire .S2_out ⟨33, by decide⟩)) false = true := by
  decide
theorem g8SupS2Out17OK :
    supOK a8FreeFacts g8SupS2Out17 (bitOfWire (wire .S2_out ⟨17, by decide⟩)) false = true := by
  decide
theorem g8SupPin12OK :
    supOK a8FreeFacts g8SupPin12 (bitOfWire (wire .S2_hi ⟨60, by decide⟩)) false = true := by
  decide
theorem g8SupPin14OK :
    supOK a8FreeFacts g8SupPin14 (bitOfWire (wire .S2_hi ⟨45, by decide⟩)) false = true := by
  decide
theorem g8SupPin20OK :
    supOK a8FreeFacts g8SupPin20 (bitOfWire (wire .S2_hi ⟨0, by decide⟩)) false = true := by
  decide
theorem g8SupPin32OK :
    supOK a8FreeFacts g8SupPin32 (bitOfWire (wire .S1_is ⟨0, by decide⟩)) false = true := by
  decide
theorem g8SupPin15OK :
    supOK a8FreeFacts g8SupPin15 (bitOfWire (wire .S2_hi ⟨43, by decide⟩)) false = true := by
  decide
theorem g8SupPin18OK :
    supOK a8FreeFacts g8SupPin18 (bitOfWire (wire .S2_hi ⟨16, by decide⟩)) false = true := by
  decide
theorem g8SupPin9OK :
    supOK a8FreeFacts g8SupPin9 (bitOfWire (wire .S2_lo ⟨33, by decide⟩)) false = true := by
  decide
theorem g8SupPin16OK :
    supOK a8FreeFacts g8SupPin16 (bitOfWire (wire .S2_hi ⟨41, by decide⟩)) false = true := by
  decide
theorem g8SupLinLo31OK :
    supOK a8FreeFacts g8SupLinLo31 (bitOfWire (wire .S1_lo ⟨31, by decide⟩) ^^^ bitOfWire (wire .S1_is ⟨14, by decide⟩) ^^^ bitOfWire (wire .S1_out ⟨31, by decide⟩) ^^^ bitOfWire (wire .S1_cb ⟨30, by decide⟩)) false = true := by
  decide
theorem g8SupLinHi32OK :
    supOK a8FreeFacts g8SupLinHi32 (bitOfWire (wire .S1_hi ⟨32, by decide⟩) ^^^ bitOfWire (wire .S1_cb ⟨31, by decide⟩) ^^^ bitOfWire (wire .S2_hi ⟨60, by decide⟩) ^^^ bitOfWire (wire .S2_hi ⟨43, by decide⟩) ^^^ bitOfWire (wire .S1_out ⟨32, by decide⟩) ^^^ bitOfWire (wire .S1_ca ⟨14, by decide⟩)) false = true := by
  decide
theorem g8SupLinLo32OK :
    supOK a8FreeFacts g8SupLinLo32 (bitOfWire (wire .S1_lo ⟨32, by decide⟩) ^^^ bitOfWire (wire .S1_cb ⟨31, by decide⟩) ^^^ bitOfWire (wire .S1_out ⟨32, by decide⟩) ^^^ bitOfWire (wire .S2_hi ⟨43, by decide⟩) ^^^ bitOfWire (wire .S1_ca ⟨14, by decide⟩)) false = true := by
  decide
theorem g8SupLinLo15OK :
    supOK a8FreeFacts g8SupLinLo15 (bitOfWire (wire .S1_lo ⟨15, by decide⟩) ^^^ bitOfWire (wire .S2_hi ⟨43, by decide⟩) ^^^ bitOfWire (wire .S2_hi ⟨45, by decide⟩) ^^^ bitOfWire (wire .S2_out ⟨17, by decide⟩) ^^^ bitOfWire (wire .S1_ca ⟨14, by decide⟩) ^^^ bitOfWire (wire .S1_cb ⟨31, by decide⟩) ^^^ bitOfWire (wire .S2_hi ⟨0, by decide⟩) ^^^ bitOfWire (wire .S2_cb ⟨16, by decide⟩) ^^^ bitOfWire (wire .S1_out ⟨32, by decide⟩) ^^^ bitOfWire (wire .S1_is ⟨0, by decide⟩)) false = true := by
  decide
theorem g8SupLinHi15OK :
    supOK a8FreeFacts g8SupLinHi15 (bitOfWire (wire .S1_hi ⟨15, by decide⟩) ^^^ bitOfWire (wire .S2_out ⟨17, by decide⟩) ^^^ bitOfWire (wire .S2_hi ⟨45, by decide⟩) ^^^ bitOfWire (wire .S1_ca ⟨14, by decide⟩) ^^^ bitOfWire (wire .S1_cb ⟨31, by decide⟩) ^^^ bitOfWire (wire .S2_hi ⟨0, by decide⟩) ^^^ bitOfWire (wire .S2_cb ⟨16, by decide⟩) ^^^ bitOfWire (wire .S1_out ⟨32, by decide⟩) ^^^ bitOfWire (wire .S1_is ⟨0, by decide⟩)) false = true := by
  decide
theorem g8SupLinLo33OK :
    supOK a8FreeFacts g8SupLinLo33 (bitOfWire (wire .S1_lo ⟨33, by decide⟩) ^^^ bitOfWire (wire .S1_is ⟨14, by decide⟩) ^^^ bitOfWire (wire .S2_hi ⟨16, by decide⟩) ^^^ bitOfWire (wire .S1_ca ⟨15, by decide⟩) ^^^ bitOfWire (wire .S2_out ⟨33, by decide⟩) ^^^ bitOfWire (wire .S1_cb ⟨30, by decide⟩) ^^^ bitOfWire (wire .S2_ca ⟨15, by decide⟩) ^^^ bitOfWire (wire .S1_cb ⟨32, by decide⟩) ^^^ bitOfWire (wire .S1_out ⟨33, by decide⟩) ^^^ bitOfWire (wire .S2_lo ⟨33, by decide⟩) ^^^ bitOfWire (wire .S2_cb ⟨32, by decide⟩) ^^^ bitOfWire (wire .S1_out ⟨31, by decide⟩)) false = true := by
  decide
theorem g8SupLinIs13OK :
    supOK a8FreeFacts g8SupLinIs13 (bitOfWire (wire .S1_is ⟨13, by decide⟩) ^^^ bitOfWire (wire .S1_ca ⟨12, by decide⟩) ^^^ bitOfWire (wire .S2_hi ⟨41, by decide⟩)) false = true := by
  decide

end XSinV.Opt.KActivityKernel
