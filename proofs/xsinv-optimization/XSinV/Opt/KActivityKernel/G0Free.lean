import XSinV.Opt.KActivityKernel.G6ClosureSem
import XSinV.Opt.KActivityKernel.G0FreeData

/-!
# Atom-0 no-cover GF(2) closure facts

This file checks the 148-fact no-cover closure certificate for atom 0 and
proves that the differences of five wires are zero:
`S1_lo[6]`, `S2_lo[34]`, `S2_lo[51]`, `S2_lo[33]` and `S2_hi[33]`.
The certificate itself is emitted by `scratch/work/xsinv-lean-g0/emit_free0.py`;
every fact and support is re-checked by kernel `decide` here.
-/

namespace XSinV.Opt.KActivityKernel

open XSinV

set_option maxRecDepth 1000000



/-- Atom-0 version of the pin test on closure facts. -/
def g0PinFactOK (f : ClosureFact) : Bool :=
  match guessPins[f.aux]? with
  | none => false
  | some p =>
      (f.cons == (atom 0).getLsbD p.bit.val) && (f.row == bitOfWire p.wire)

/-- Atom-0 fact validator (same as `validFact` with the atom-0 pin test). -/
def g0ValidFact (facts : List ClosureFact) (f : ClosureFact) : Bool :=
  if f.tag = 0 then gateFactOK f
  else if f.tag = 1 then outFactOK f
  else if f.tag = 2 then g0PinFactOK f
  else if f.tag = 3 then coverFactOK f
  else if f.tag = 4 then propFactOK facts f
  else false

theorem g0PinFact_sem {v v' : Valuation} {g : W40}
    (hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val)
    (hp' : ∀ p ∈ guessPins, v' p.wire = (g ^^^ atom 0).getLsbD p.bit.val)
    {f : ClosureFact} (hf : g0PinFactOK f = true) :
    wireParity (diffVal v v') f.row = f.cons := by
  unfold g0PinFactOK at hf
  cases hg : guessPins[f.aux]? with
  | none => simp [hg] at hf
  | some p =>
      simp only [hg, Bool.and_eq_true, beq_iff_eq] at hf
      obtain ⟨hcons, hrow⟩ := hf
      have hmem : p ∈ guessPins := List.mem_of_getElem? hg
      have hxor : (g ^^^ atom 0).getLsbD p.bit.val =
          (g.getLsbD p.bit.val ^^ (atom 0).getLsbD p.bit.val) :=
        BitVec.getLsbD_xor ..
      rw [hrow, wireParity_bitOfWire]
      unfold diffVal
      rw [hp p hmem, hp' p hmem, hxor, hcons]
      cases g.getLsbD p.bit.val <;> cases (atom 0).getLsbD p.bit.val <;> rfl


theorem g0FreeValid : g0FreeFacts.all (g0ValidFact g0FreeFacts) = true := by decide

/-- No fact of the no-cover list is a cover fact. -/
theorem g0FreeNoCover : g0FreeFacts.all (fun f => f.tag != 3) = true := by decide

def g0FreeOrderCheck : Bool :=
  (List.range g0FreeFacts.length).all (fun i =>
    match g0FreeFacts[i]? with
    | none => false
    | some f =>
        f.s0.all (fun j => j < i) && f.s1.all (fun j => j < i) &&
          f.s2.all (fun j => j < i))

theorem g0FreeOrderOK_true : g0FreeOrderCheck = true := by decide

theorem g0Free_facts_hold (v v' : Valuation) (g : W40)
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    (hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v')
    (hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val)
    (hp' : ∀ p ∈ guessPins, v' p.wire = (g ^^^ atom 0).getLsbD p.bit.val)
    (ho1 : ∀ i : Fin 64, v (wire .S1_out i) = v' (wire .S1_out i))
    (ho2 : ∀ i : Fin 64, v (wire .S2_out i) = v' (wire .S2_out i)) :
    ∀ i (hi : i < g0FreeFacts.length),
      wireParity (diffVal v v') g0FreeFacts[i].row = g0FreeFacts[i].cons := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    let f := g0FreeFacts[i]
    have hfi : g0ValidFact g0FreeFacts f = true := by
      have h := (List.all_eq_true.mp g0FreeValid) (g0FreeFacts[i])
        (List.mem_iff_getElem.mpr ⟨i, hi, rfl⟩)
      exact h
    change wireParity (diffVal v v') f.row = f.cons
    have hfival : g0ValidFact g0FreeFacts f = true := hfi
    unfold g0ValidFact at hfival
    by_cases h0 : f.tag = 0
    · have hg : gateFactOK f = true := by simpa [h0] using hfival
      exact gateFact_sem hv hv' hg
    · by_cases h1 : f.tag = 1
      · have hg : outFactOK f = true := by simpa [h0, h1] using hfival
        exact outFact_sem ho1 ho2 hg
      · by_cases h2 : f.tag = 2
        · have hg : g0PinFactOK f = true := by simpa [h0, h1, h2] using hfival
          exact g0PinFact_sem hp hp' hg
        · by_cases h3 : f.tag = 3
          · exfalso
            have hmem : f ∈ g0FreeFacts := by
              change g0FreeFacts[i] ∈ g0FreeFacts
              exact List.mem_iff_getElem.mpr ⟨i, hi, rfl⟩
            have hnc := (List.all_eq_true.mp g0FreeNoCover) f hmem
            simp [h3] at hnc
          · by_cases h4 : f.tag = 4
            · have hprop : propFactOK g0FreeFacts f = true := by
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
                    have hord := g0FreeOrderOK_true
                    unfold g0FreeOrderCheck at hord
                    rw [List.all_eq_true] at hord
                    have hordi := hord i (List.mem_range.mpr hi)
                    have hgeti : g0FreeFacts[i]? = some f := List.getElem?_eq_getElem hi
                    rw [hgeti] at hordi
                    simp only [Bool.and_eq_true] at hordi
                    obtain ⟨⟨hs0, hs1⟩, hs2⟩ := hordi
                    have hb0 : ∀ j ∈ f.s0, j < i :=
                      fun j hj => by simpa using (List.all_eq_true.mp hs0 j hj)
                    have hb1 : ∀ j ∈ f.s1, j < i :=
                      fun j hj => by simpa using (List.all_eq_true.mp hs1 j hj)
                    have hb2 : ∀ j ∈ f.s2, j < i :=
                      fun j hj => by simpa using (List.all_eq_true.mp hs2 j hj)
                    have hr0 : ∀ j (hj : j < g0FreeFacts.length), j ∈ f.s0 →
                        wireParity (diffVal v v') g0FreeFacts[j].row = g0FreeFacts[j].cons := by
                      intro j hj hmem
                      exact ih j (hb0 j hmem) (by omega)
                    have hr1 : ∀ j (hj : j < g0FreeFacts.length), j ∈ f.s1 →
                        wireParity (diffVal v v') g0FreeFacts[j].row = g0FreeFacts[j].cons := by
                      intro j hj hmem
                      exact ih j (hb1 j hmem) (by omega)
                    have hr2 : ∀ j (hj : j < g0FreeFacts.length), j ∈ f.s2 →
                        wireParity (diffVal v v') g0FreeFacts[j].row = g0FreeFacts[j].cons := by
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
                        have hda := supAny_sound (diffVal v v') g0FreeFacts f.s0 f.s1 f.s2
                          (bitOfWire a) hA hr0 hr1 hr2
                        have hdb := supAny_sound (diffVal v v') g0FreeFacts f.s0 f.s1 f.s2
                          (bitOfWire b) hB hr0 hr1 hr2
                        have hdc := supAny_sound (diffVal v v') g0FreeFacts f.s0 f.s1 f.s2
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
                        have hda := supAny_sound (diffVal v v') g0FreeFacts f.s0 f.s1 f.s2
                          (bitOfWire a) hA hr0 hr1 hr2
                        have hdb := supAny_sound (diffVal v v') g0FreeFacts f.s0 f.s1 f.s2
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

theorem g0FreeSupLo6OK :
    supOK g0FreeFacts g0FreeSupLo6
      (bitOfWire (wire .S1_lo ⟨6, by decide⟩)) false = true := by decide
theorem g0FreeSupLo34OK :
    supOK g0FreeFacts g0FreeSupLo34
      (bitOfWire (wire .S2_lo ⟨34, by decide⟩)) false = true := by decide
theorem g0FreeSupLo51OK :
    supOK g0FreeFacts g0FreeSupLo51
      (bitOfWire (wire .S2_lo ⟨51, by decide⟩)) false = true := by decide
theorem g0FreeSupLo33OK :
    supOK g0FreeFacts g0FreeSupLo33
      (bitOfWire (wire .S2_lo ⟨33, by decide⟩)) false = true := by decide
theorem g0FreeSupHi33OK :
    supOK g0FreeFacts g0FreeSupHi33
      (bitOfWire (wire .S2_hi ⟨33, by decide⟩)) false = true := by decide

/-- The no-cover closure yields these five zero wire differences. -/
theorem g0Free_five_zeros (v v' : Valuation) (g : W40)
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    (hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v')
    (hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val)
    (hp' : ∀ p ∈ guessPins, v' p.wire = (g ^^^ atom 0).getLsbD p.bit.val)
    (ho1 : ∀ i : Fin 64, v (wire .S1_out i) = v' (wire .S1_out i))
    (ho2 : ∀ i : Fin 64, v (wire .S2_out i) = v' (wire .S2_out i)) :
    diffVal v v' (wire .S1_lo ⟨6, by decide⟩) = false ∧
    diffVal v v' (wire .S2_lo ⟨34, by decide⟩) = false ∧
    diffVal v v' (wire .S2_lo ⟨51, by decide⟩) = false ∧
    diffVal v v' (wire .S2_lo ⟨33, by decide⟩) = false ∧
    diffVal v v' (wire .S2_hi ⟨33, by decide⟩) = false := by
  have hsem := g0Free_facts_hold v v' g hv hv' hp hp' ho1 ho2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := supOK_sound (diffVal v v') g0FreeFacts g0FreeSupLo6
      (bitOfWire (wire .S1_lo ⟨6, by decide⟩)) false g0FreeSupLo6OK
      (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  · have h := supOK_sound (diffVal v v') g0FreeFacts g0FreeSupLo34
      (bitOfWire (wire .S2_lo ⟨34, by decide⟩)) false g0FreeSupLo34OK
      (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  · have h := supOK_sound (diffVal v v') g0FreeFacts g0FreeSupLo51
      (bitOfWire (wire .S2_lo ⟨51, by decide⟩)) false g0FreeSupLo51OK
      (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  · have h := supOK_sound (diffVal v v') g0FreeFacts g0FreeSupLo33
      (bitOfWire (wire .S2_lo ⟨33, by decide⟩)) false g0FreeSupLo33OK
      (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  · have h := supOK_sound (diffVal v v') g0FreeFacts g0FreeSupHi33
      (bitOfWire (wire .S2_hi ⟨33, by decide⟩)) false g0FreeSupHi33OK
      (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h

end XSinV.Opt.KActivityKernel
