import XSinV.Opt.KActivityKernel.G6Closure
import XSinV.Circuit.S2Kernel

set_option maxRecDepth 1000000

/-!
# Semantics of the atom-6 closure certificate

This file proves the soundness of the Boolean validator in `G6Closure.lean`
and derives the kernel-only closure statement: if two valuations satisfy all
600 gate equations, have the same outputs, pins for `g` and `g ^^^ atom 6`,
and agree on the single cover wire `S1_hi[31]`, then they agree on all 128
state wires.  No native decision procedure is used.
-/

namespace XSinV.Opt.KActivityKernel

open XSinV

/-- Pointwise difference of two valuations. -/
def diffVal (v v' : Valuation) : Valuation := fun w => v w ^^ v' w

theorem wireParity_diff (v v' : Valuation) (m : BitVec 768) :
    wireParity (diffVal v v') m = (wireParity v m ^^ wireParity v' m) := by
  unfold wireParity GF2.parity
  have hfun : (fun i => m.getLsbD i && wireVar (diffVal v v') i) =
      (fun i => (m.getLsbD i && wireVar v i) ^^ (m.getLsbD i && wireVar v' i)) := by
    funext i
    have hv : wireVar (diffVal v v') i = (wireVar v i ^^ wireVar v' i) := by
      unfold wireVar diffVal
      split <;> rfl
    rw [hv]
    cases m.getLsbD i <;> cases wireVar v i <;> cases wireVar v' i <;> rfl
  rw [hfun, GF2.xorFold_xor]

theorem diffVal_eq_false_iff (v v' : Valuation) (w : Wire) :
    diffVal v v' w = false ↔ v w = v' w := by
  unfold diffVal
  cases v w <;> cases v' w <;> simp

theorem eq_of_wireParity_bitOfWire_false {v v' : Valuation} {w : Wire}
    (h : wireParity (diffVal v v') (bitOfWire w) = false) : v w = v' w := by
  rw [wireParity_bitOfWire] at h
  exact (diffVal_eq_false_iff v v' w).mp h

/-! ## Linear combination soundness -/

theorem supXor_sound (d : Valuation) (facts : List ClosureFact) :
    ∀ (ids : List Nat) (r : BitVec 768) (c : Bool),
      supXor facts ids = some (r, c) →
      (∀ j (hj : j < facts.length), j ∈ ids →
        wireParity d facts[j].row = facts[j].cons) →
      wireParity d r = c := by
  intro ids
  induction ids with
  | nil =>
      intro r c h _
      simp only [supXor, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact wireParity_zero d
  | cons i is ih =>
      intro r c h hrows
      cases hf : facts[i]? with
      | none => simp [supXor, hf] at h
      | some f =>
          cases hs : supXor facts is with
          | none => simp [supXor, hf, hs] at h
          | some rc =>
              simp only [supXor, hf, hs, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [wireParity_xor, ih rc.1 rc.2 hs]
              · have hi_lt : i < facts.length := by
                  have hh := List.getElem?_eq_some_iff.mp hf
                  exact hh.choose
                have hfact : facts[i] = f := by
                  have hh := List.getElem?_eq_some_iff.mp hf
                  exact hh.choose_spec
                have hrowi := hrows i hi_lt (by simp)
                rw [hfact] at hrowi
                rw [hrowi]
              · intro j hj hmem
                exact hrows j hj (by simp [hmem])

theorem supOK_sound (d : Valuation) (facts : List ClosureFact) (ids : List Nat)
    (target : BitVec 768) (tc : Bool)
    (h : supOK facts ids target tc = true)
    (hrows : ∀ j (hj : j < facts.length), j ∈ ids →
      wireParity d facts[j].row = facts[j].cons) :
    wireParity d target = tc := by
  unfold supOK at h
  cases hs : supXor facts ids with
  | none => simp [hs] at h
  | some rc =>
      rw [hs] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h1, h2⟩ := h
      rw [← h1, ← h2]
      exact supXor_sound d facts ids rc.1 rc.2 hs hrows

theorem supAny_sound (d : Valuation) (facts : List ClosureFact) (s0 s1 s2 : List Nat)
    (target : BitVec 768)
    (h : supAny facts s0 s1 s2 target = true)
    (h0 : ∀ j (hj : j < facts.length), j ∈ s0 →
      wireParity d facts[j].row = facts[j].cons)
    (h1 : ∀ j (hj : j < facts.length), j ∈ s1 →
      wireParity d facts[j].row = facts[j].cons)
    (h2 : ∀ j (hj : j < facts.length), j ∈ s2 →
      wireParity d facts[j].row = facts[j].cons) :
    wireParity d target = false := by
  unfold supAny at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact supOK_sound d facts s0 target false h h0
  · exact supOK_sound d facts s1 target false h h1
  · exact supOK_sound d facts s2 target false h h2

/-! ## Validity of facts from the chunked `decide` certificates -/

theorem validFact_of_chunkOK {lo hi i : Nat}
    (hc : chunkOK lo hi = true) (hlo : lo ≤ i) (hhi : i < hi)
    (hN : i < g6Facts.length) :
    validFact g6Facts g6Facts[i] = true := by
  unfold chunkOK at hc
  rw [List.all_eq_true] at hc
  have h := hc (i - lo) (List.mem_range.mpr (by omega))
  have h1 : lo + (i - lo) = i := by omega
  rw [h1] at h
  rw [List.getElem?_eq_getElem hN] at h
  simpa using h

theorem g6All_valid : g6Facts.all (validFact g6Facts) = true := by
  rw [List.all_eq_true]
  intro f hf
  rw [List.mem_iff_getElem] at hf
  rcases hf with ⟨i, hi, rfl⟩
  have hlen : g6Facts.length = 660 := by decide
  have hi660 : i < 660 := by rw [← hlen]; exact hi
  by_cases h1 : i < 100
  · exact validFact_of_chunkOK g6Chunk0 (by omega) h1 hi
  · by_cases h2 : i < 200
    · exact validFact_of_chunkOK g6Chunk1 (by omega) h2 hi
    · by_cases h3 : i < 300
      · exact validFact_of_chunkOK g6Chunk2 (by omega) h3 hi
      · by_cases h4 : i < 400
        · exact validFact_of_chunkOK g6Chunk3 (by omega) h4 hi
        · by_cases h5 : i < 500
          · exact validFact_of_chunkOK g6Chunk4 (by omega) h5 hi
          · by_cases h6 : i < 600
            · exact validFact_of_chunkOK g6Chunk5 (by omega) h6 hi
            · exact validFact_of_chunkOK g6Chunk6 (by omega) hi660 hi

/-! ## One-fact semantics -/

theorem gateFact_sem {v v' : Valuation}
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hv' : ∀ g ∈ CutsetCircuit, v' g.lhs = g.op.eval v')
    {f : ClosureFact} (hf : gateFactOK f = true) :
    wireParity (diffVal v v') f.row = f.cons := by
  unfold gateFactOK at hf
  rw [Bool.and_eq_true] at hf
  obtain ⟨hcf, hg⟩ := hf
  have hcons : f.cons = false := by simpa using hcf
  cases hget : CutsetCircuit[f.aux]? with
  | none => simp [hget] at hg
  | some g =>
      cases hr : linearRow? g with
      | none => simp [hget, hr] at hg
      | some r =>
          simp only [hget, hr, beq_iff_eq] at hg
          have hgmem : g ∈ CutsetCircuit := List.mem_of_getElem? hget
          have h1 := wireParity_linearRow_of_sat (hv g hgmem) hr
          have h2 := wireParity_linearRow_of_sat (hv' g hgmem) hr
          have hd : wireParity (diffVal v v') r = false := by
            rw [wireParity_diff, h1, h2]
            simp
          rw [← hg, hd, hcons]

theorem wireGroup_beq_eq {a b : WireGroup} (h : (a == b) = true) : a = b := by
  revert h
  cases a <;> cases b <;> decide

theorem outFact_sem {v v' : Valuation}
    (ho1 : ∀ i : Fin 64, v (wire .S1_out i) = v' (wire .S1_out i))
    (ho2 : ∀ i : Fin 64, v (wire .S2_out i) = v' (wire .S2_out i))
    {f : ClosureFact} (hf : outFactOK f = true) :
    wireParity (diffVal v v') f.row = f.cons := by
  unfold outFactOK at hf
  by_cases h : f.aux < 768
  · rw [dif_pos h] at hf
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hf
    obtain ⟨⟨hcons, hrow⟩, hgrp⟩ := hf
    rw [hrow, hcons, wireParity_bitOfWire]
    let w := wireOfIndex ⟨f.aux, h⟩
    change diffVal v v' w = false
    rcases hgrp with hgrp | hgrp
    · have hgrp' : w.1 = WireGroup.S1_out := wireGroup_beq_eq hgrp
      rcases w with ⟨grp, i⟩
      simp only at hgrp'
      subst hgrp'
      unfold diffVal
      have hh : v (WireGroup.S1_out, i) = v' (WireGroup.S1_out, i) := ho1 i
      rw [hh]
      simp
    · have hgrp' : w.1 = WireGroup.S2_out := wireGroup_beq_eq hgrp
      rcases w with ⟨grp, i⟩
      simp only at hgrp'
      subst hgrp'
      unfold diffVal
      have hh : v (WireGroup.S2_out, i) = v' (WireGroup.S2_out, i) := ho2 i
      rw [hh]
      simp
  · rw [dif_neg h] at hf
    simp at hf

theorem pinFact_sem {v v' : Valuation} {g : W40}
    (hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val)
    (hp' : ∀ p ∈ guessPins, v' p.wire = (g ^^^ atom 6).getLsbD p.bit.val)
    {f : ClosureFact} (hf : pinFactOK f = true) :
    wireParity (diffVal v v') f.row = f.cons := by
  unfold pinFactOK at hf
  cases hg : guessPins[f.aux]? with
  | none => simp [hg] at hf
  | some p =>
      simp only [hg, Bool.and_eq_true, beq_iff_eq] at hf
      obtain ⟨hcons, hrow⟩ := hf
      have hmem : p ∈ guessPins := List.mem_of_getElem? hg
      have hxor : (g ^^^ atom 6).getLsbD p.bit.val =
          (g.getLsbD p.bit.val ^^ (atom 6).getLsbD p.bit.val) :=
        BitVec.getLsbD_xor ..
      rw [hrow, wireParity_bitOfWire]
      unfold diffVal
      rw [hp p hmem, hp' p hmem, hxor, hcons]
      cases g.getLsbD p.bit.val <;> cases (atom 6).getLsbD p.bit.val <;> rfl

theorem coverFact_sem {v v' : Valuation}
    (hc : v (wire .S1_hi ⟨31, by decide⟩) = v' (wire .S1_hi ⟨31, by decide⟩))
    {f : ClosureFact} (hf : coverFactOK f = true) :
    wireParity (diffVal v v') f.row = f.cons := by
  unfold coverFactOK at hf
  rw [Bool.and_eq_true] at hf
  obtain ⟨hcf, hrow⟩ := hf
  have hcons : f.cons = false := by simpa using hcf
  have hrow' : f.row = bitOfWire (wire .S1_hi ⟨31, by decide⟩) := by
    simpa using hrow
  rw [hrow', hcons, wireParity_bitOfWire]
  unfold diffVal
  rw [hc]
  simp

/-! ## Induction over the facts -/

theorem facts_hold (v v' : Valuation) (g : W40)
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    (hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v')
    (hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val)
    (hp' : ∀ p ∈ guessPins, v' p.wire = (g ^^^ atom 6).getLsbD p.bit.val)
    (ho1 : ∀ i : Fin 64, v (wire .S1_out i) = v' (wire .S1_out i))
    (ho2 : ∀ i : Fin 64, v (wire .S2_out i) = v' (wire .S2_out i))
    (hcover : v (wire .S1_hi ⟨31, by decide⟩) = v' (wire .S1_hi ⟨31, by decide⟩)) :
    ∀ i (hi : i < g6Facts.length),
      wireParity (diffVal v v') g6Facts[i].row = g6Facts[i].cons := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    let f := g6Facts[i]
    have hfi : validFact g6Facts f = true := by
      have h := (List.all_eq_true.mp g6All_valid) (g6Facts[i])
        (List.mem_iff_getElem.mpr ⟨i, hi, rfl⟩)
      exact h
    change wireParity (diffVal v v') f.row = f.cons
    have hfival : validFact g6Facts f = true := hfi
    unfold validFact at hfival
    by_cases h0 : f.tag = 0
    · have hg : gateFactOK f = true := by simpa [h0] using hfival
      exact gateFact_sem hv hv' hg
    · by_cases h1 : f.tag = 1
      · have hg : outFactOK f = true := by simpa [h0, h1] using hfival
        exact outFact_sem ho1 ho2 hg
      · by_cases h2 : f.tag = 2
        · have hg : pinFactOK f = true := by simpa [h0, h1, h2] using hfival
          exact pinFact_sem hp hp' hg
        · by_cases h3 : f.tag = 3
          · have hg : coverFactOK f = true := by simpa [h0, h1, h2, h3] using hfival
            exact coverFact_sem hcover hg
          · by_cases h4 : f.tag = 4
            · have hprop : propFactOK g6Facts f = true := by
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
                    have hord := g6OrderCheck_true
                    unfold orderCheck at hord
                    rw [List.all_eq_true] at hord
                    have hordi := hord i (List.mem_range.mpr hi)
                    have hgeti : g6Facts[i]? = some f := List.getElem?_eq_getElem hi
                    rw [hgeti] at hordi
                    simp only [Bool.and_eq_true] at hordi
                    obtain ⟨⟨hs0, hs1⟩, hs2⟩ := hordi
                    have hb0 : ∀ j ∈ f.s0, j < i :=
                      fun j hj => by simpa using (List.all_eq_true.mp hs0 j hj)
                    have hb1 : ∀ j ∈ f.s1, j < i :=
                      fun j hj => by simpa using (List.all_eq_true.mp hs1 j hj)
                    have hb2 : ∀ j ∈ f.s2, j < i :=
                      fun j hj => by simpa using (List.all_eq_true.mp hs2 j hj)
                    have hr0 : ∀ j (hj : j < g6Facts.length), j ∈ f.s0 →
                        wireParity (diffVal v v') g6Facts[j].row = g6Facts[j].cons := by
                      intro j hj hmem
                      exact ih j (hb0 j hmem) (by omega)
                    have hr1 : ∀ j (hj : j < g6Facts.length), j ∈ f.s1 →
                        wireParity (diffVal v v') g6Facts[j].row = g6Facts[j].cons := by
                      intro j hj hmem
                      exact ih j (hb1 j hmem) (by omega)
                    have hr2 : ∀ j (hj : j < g6Facts.length), j ∈ f.s2 →
                        wireParity (diffVal v v') g6Facts[j].row = g6Facts[j].cons := by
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
                        have hda := supAny_sound (diffVal v v') g6Facts f.s0 f.s1 f.s2
                          (bitOfWire a) hA hr0 hr1 hr2
                        have hdb := supAny_sound (diffVal v v') g6Facts f.s0 f.s1 f.s2
                          (bitOfWire b) hB hr0 hr1 hr2
                        have hdc := supAny_sound (diffVal v v') g6Facts f.s0 f.s1 f.s2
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
                        have hda := supAny_sound (diffVal v v') g6Facts f.s0 f.s1 f.s2
                          (bitOfWire a) hA hr0 hr1 hr2
                        have hdb := supAny_sound (diffVal v v') g6Facts f.s0 f.s1 f.s2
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

theorem g6_state_eq (v v' : Valuation) (g : W40)
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    (hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v')
    (hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val)
    (hp' : ∀ p ∈ guessPins, v' p.wire = (g ^^^ atom 6).getLsbD p.bit.val)
    (ho1 : ∀ i : Fin 64, v (wire .S1_out i) = v' (wire .S1_out i))
    (ho2 : ∀ i : Fin 64, v (wire .S2_out i) = v' (wire .S2_out i))
    (hcover : v (wire .S1_hi ⟨31, by decide⟩) = v' (wire .S1_hi ⟨31, by decide⟩)) :
    (∀ i : Fin 64, v (wire .S1_lo i) = v' (wire .S1_lo i)) ∧
    (∀ i : Fin 64, v (wire .S1_hi i) = v' (wire .S1_hi i)) := by
  have hmain := facts_hold v v' g hv hv' hp hp' ho1 ho2 hcover
  have hst := g6StateCheck_true
  unfold stateCheck at hst
  rw [Bool.and_eq_true] at hst
  obtain ⟨hlen, hall⟩ := hst
  rw [List.all_eq_true] at hall
  constructor
  · intro j
    have hsup := hall ⟨j.val, by omega⟩ (List.mem_finRange _)
    have hpar : wireParity (diffVal v v') (bitOfWire (wire .S1_lo j)) = false := by
      have h := supOK_sound (diffVal v v') g6Facts (g6StateSupports.getD j.val [])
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
      have h := supOK_sound (diffVal v v') g6Facts (g6StateSupports.getD (64 + j.val) [])
        (bitOfWire (stateWireAt (64 + j.val) (by omega))) false hsup
        (fun k hk _ => hmain k hk)
      have hsw : stateWireAt (64 + j.val) (by omega) = wire .S1_hi j := by
        unfold stateWireAt
        have hlt : ¬ (64 + j.val < 64) := by omega
        simp [hlt]
      simpa [hsw] using h
    exact eq_of_wireParity_bitOfWire_false hpar

theorem pin_values_of_pinMatch (o : Output) (g : W40) :
    ∀ p ∈ guessPins, evalCircuit o g p.wire = g.getLsbD p.bit.val := by
  intro p hp
  have h := pinMatchA_evalCircuit o g
  unfold pinMatchA at h
  rw [List.all_eq_true] at h
  have hh := h p hp
  simpa using hh

theorem G6_of_cover (o : Output) (g : W40)
    (hc : (wireWord (evalCircuit o (g ^^^ atom 6)) .S1_hi).getLsbD 31 =
      (wireWord (evalCircuit o g) .S1_hi).getLsbD 31) :
    G o g (6 : Fin 10) = true := by
  let v := evalCircuit o g
  let v' := evalCircuit o (g ^^^ atom 6)
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v :=
    evalCircuit_satisfies o g
  have hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v' :=
    evalCircuit_satisfies o (g ^^^ atom 6)
  have hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val :=
    pin_values_of_pinMatch o g
  have hp' : ∀ p ∈ guessPins, v' p.wire = (g ^^^ atom 6).getLsbD p.bit.val :=
    pin_values_of_pinMatch o (g ^^^ atom 6)
  have ho1 : ∀ i : Fin 64, v (wire .S1_out i) = v' (wire .S1_out i) := by
    intro i
    have h1 := wireWord_getLsbD (evalCircuit o g) .S1_out i
    rw [evalCircuit_out1 o g] at h1
    have h2 := wireWord_getLsbD (evalCircuit o (g ^^^ atom 6)) .S1_out i
    rw [evalCircuit_out1 o (g ^^^ atom 6)] at h2
    exact h1.symm.trans h2
  have ho2 : ∀ i : Fin 64, v (wire .S2_out i) = v' (wire .S2_out i) := by
    intro i
    have h1 := wireWord_getLsbD (evalCircuit o g) .S2_out i
    rw [evalCircuit_out2 o g] at h1
    have h2 := wireWord_getLsbD (evalCircuit o (g ^^^ atom 6)) .S2_out i
    rw [evalCircuit_out2 o (g ^^^ atom 6)] at h2
    exact h1.symm.trans h2
  have hcv : v (wire .S1_hi ⟨31, by decide⟩) = v' (wire .S1_hi ⟨31, by decide⟩) := by
    dsimp only [v, v']
    simp only [wire]
    have h1 := wireWord_getLsbD (evalCircuit o (g ^^^ atom 6)) .S1_hi ⟨31, by decide⟩
    have h2 := wireWord_getLsbD (evalCircuit o g) .S1_hi ⟨31, by decide⟩
    rw [← h1, ← h2]
    exact hc.symm
  have hs := g6_state_eq v v' g hv hv' hp hp' ho1 ho2 hcv
  have hlo : wireWord v .S1_lo = wireWord v' .S1_lo := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [wireWord_getLsbD_nat v .S1_lo i hi, wireWord_getLsbD_nat v' .S1_lo i hi]
    exact hs.1 ⟨i, hi⟩
  have hhi : wireWord v .S1_hi = wireWord v' .S1_hi := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [wireWord_getLsbD_nat v .S1_hi i hi, wireWord_getLsbD_nat v' .S1_hi i hi]
    exact hs.2 ⟨i, hi⟩
  have hrec : recovered o (g ^^^ atom 6) = recovered o g := by
    unfold recovered
    dsimp only
    rw [hlo, hhi]
  unfold G flipGuess
  simp [hrec]

theorem cover_of_G6 (o : Output) (g : W40) (hG : G o g (6 : Fin 10) = true) :
    (wireWord (evalCircuit o (g ^^^ atom 6)) .S1_hi).getLsbD 31 =
      (wireWord (evalCircuit o g) .S1_hi).getLsbD 31 := by
  have h := recovered_flip_of_G hG
  have hh := congrArg (fun s : State => s.hi.getLsbD 31) h
  simpa [flipGuess, recovered] using hh

theorem G6_iff_cover (o : Output) (g : W40) :
    G o g (6 : Fin 10) = true ↔
      (wireWord (evalCircuit o (g ^^^ atom 6)) .S1_hi).getLsbD 31 =
        (wireWord (evalCircuit o g) .S1_hi).getLsbD 31 :=
  ⟨cover_of_G6 o g, G6_of_cover o g⟩

end XSinV.Opt.KActivityKernel
