import XSinV.Opt.KActivityKernel.A4CoverSem
import XSinV.Opt.KActivityKernel.A4FreeData

/-!
# Kernel-only proof of the atom-4 activity identity

Atom 4 flips guess bit 22 = `S1_ca[29]`.  The unconditional GF(2) closure
fact list (30 facts) gives

  d(S1_ca[29])=1, d(S1_hi[30])=0, d(S1_lo[30])=0, d(S1_cb[30])=0,
  d(S1_cb[46])=1, d(S1_is[30])=1, d(S1_lo[47])=0,

and the two linearized state wires

  d(S1_hi[31]) = d(S1_ca[30]),   d(S1_hi[48]) = d(S1_cb[47]).

Gate 22 (`S1_ca[30] = maj(S1_ca[29], S1_hi[30], S1_lo[30])`) gives
d(S1_ca[30]) = v(S1_hi[30]) ^ v(S1_lo[30]) = aBit g (gate 4 + pin 13), so
d(S1_hi[31]) = aBit g.  Gate 49 (`S1_cb[47] = maj(S1_cb[46], S1_is[30],
S1_lo[47])`) gives d(S1_cb[47]) = v(S1_cb[46]) ^ v(S1_is[30]) ^ 1, and gates
6,7,13 plus pins 2,21,28 and output o1[47] give
v(S1_cb[46]) ^ v(S1_is[30]) = dLinBit g ^ o1[47], so
d(S1_hi[48]) = D ^ 1.  Together with the cover-based closure
(cover31 and cover48 imply all state wires equal) this yields
G o g 4 = (!aBit g) && D.
-/

namespace XSinV.Opt.KActivityKernel

open XSinV

set_option maxRecDepth 1000000

theorem a4FreeValid : a4FreeFacts.all (a4ValidFact a4FreeFacts) = true := by decide
theorem a4FreeNoCover : a4FreeFacts.all (fun f => f.tag != 3) = true := by decide

def a4FreeOrderCheck : Bool :=
  (List.range a4FreeFacts.length).all (fun i =>
    match a4FreeFacts[i]? with
    | none => false
    | some f =>
        f.s0.all (fun j => j < i) && f.s1.all (fun j => j < i) &&
          f.s2.all (fun j => j < i))

theorem a4FreeOrderOK_true : a4FreeOrderCheck = true := by decide

theorem a4Free_facts_hold (v v' : Valuation) (g : W40)
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    (hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v')
    (hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val)
    (hp' : ∀ p ∈ guessPins, v' p.wire = (g ^^^ atom 4).getLsbD p.bit.val)
    (ho1 : ∀ i : Fin 64, v (wire .S1_out i) = v' (wire .S1_out i))
    (ho2 : ∀ i : Fin 64, v (wire .S2_out i) = v' (wire .S2_out i)) :
    ∀ i (hi : i < a4FreeFacts.length),
      wireParity (diffVal v v') a4FreeFacts[i].row = a4FreeFacts[i].cons := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    let f := a4FreeFacts[i]
    have hfi : a4ValidFact a4FreeFacts f = true := by
      have h := (List.all_eq_true.mp a4FreeValid) (a4FreeFacts[i])
        (List.mem_iff_getElem.mpr ⟨i, hi, rfl⟩)
      exact h
    change wireParity (diffVal v v') f.row = f.cons
    have hfival : a4ValidFact a4FreeFacts f = true := hfi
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
          · exfalso
            have hmem : f ∈ a4FreeFacts := by
              change a4FreeFacts[i] ∈ a4FreeFacts
              exact List.mem_iff_getElem.mpr ⟨i, hi, rfl⟩
            have hnc := (List.all_eq_true.mp a4FreeNoCover) f hmem
            simp [h3] at hnc
          · by_cases h4 : f.tag = 4
            · have hprop : propFactOK a4FreeFacts f = true := by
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
                    have hord := a4FreeOrderOK_true
                    unfold a4FreeOrderCheck at hord
                    rw [List.all_eq_true] at hord
                    have hordi := hord i (List.mem_range.mpr hi)
                    have hgeti : a4FreeFacts[i]? = some f := List.getElem?_eq_getElem hi
                    rw [hgeti] at hordi
                    simp only [Bool.and_eq_true] at hordi
                    obtain ⟨⟨hs0, hs1⟩, hs2⟩ := hordi
                    have hb0 : ∀ j ∈ f.s0, j < i :=
                      fun j hj => by simpa using (List.all_eq_true.mp hs0 j hj)
                    have hb1 : ∀ j ∈ f.s1, j < i :=
                      fun j hj => by simpa using (List.all_eq_true.mp hs1 j hj)
                    have hb2 : ∀ j ∈ f.s2, j < i :=
                      fun j hj => by simpa using (List.all_eq_true.mp hs2 j hj)
                    have hr0 : ∀ j (hj : j < a4FreeFacts.length), j ∈ f.s0 →
                        wireParity (diffVal v v') a4FreeFacts[j].row = a4FreeFacts[j].cons := by
                      intro j hj hmem
                      exact ih j (hb0 j hmem) (by omega)
                    have hr1 : ∀ j (hj : j < a4FreeFacts.length), j ∈ f.s1 →
                        wireParity (diffVal v v') a4FreeFacts[j].row = a4FreeFacts[j].cons := by
                      intro j hj hmem
                      exact ih j (hb1 j hmem) (by omega)
                    have hr2 : ∀ j (hj : j < a4FreeFacts.length), j ∈ f.s2 →
                        wireParity (diffVal v v') a4FreeFacts[j].row = a4FreeFacts[j].cons := by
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
                        have hda := supAny_sound (diffVal v v') a4FreeFacts f.s0 f.s1 f.s2
                          (bitOfWire a) hA hr0 hr1 hr2
                        have hdb := supAny_sound (diffVal v v') a4FreeFacts f.s0 f.s1 f.s2
                          (bitOfWire b) hB hr0 hr1 hr2
                        have hdc := supAny_sound (diffVal v v') a4FreeFacts f.s0 f.s1 f.s2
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
                        have hda := supAny_sound (diffVal v v') a4FreeFacts f.s0 f.s1 f.s2
                          (bitOfWire a) hA hr0 hr1 hr2
                        have hdb := supAny_sound (diffVal v v') a4FreeFacts f.s0 f.s1 f.s2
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





/-! ## Target support checks from the 30-fact closure certificate -/

theorem g4SupCa29OK :
    supOK a4FreeFacts g4SupCa29 (bitOfWire (wire .S1_ca ⟨29, by decide⟩)) true = true := by
  decide
theorem g4SupHi30OK :
    supOK a4FreeFacts g4SupHi30 (bitOfWire (wire .S1_hi ⟨30, by decide⟩)) false = true := by
  decide
theorem g4SupLo30OK :
    supOK a4FreeFacts g4SupLo30 (bitOfWire (wire .S1_lo ⟨30, by decide⟩)) false = true := by
  decide
theorem g4SupCb30OK :
    supOK a4FreeFacts g4SupCb30 (bitOfWire (wire .S1_cb ⟨30, by decide⟩)) false = true := by
  decide
theorem g4SupCb46OK :
    supOK a4FreeFacts g4SupCb46 (bitOfWire (wire .S1_cb ⟨46, by decide⟩)) true = true := by
  decide
theorem g4SupIs30OK :
    supOK a4FreeFacts g4SupIs30 (bitOfWire (wire .S1_is ⟨30, by decide⟩)) true = true := by
  decide
theorem g4SupLo47OK :
    supOK a4FreeFacts g4SupLo47 (bitOfWire (wire .S1_lo ⟨47, by decide⟩)) false = true := by
  decide
theorem g4SupHi31EqCa30OK :
    supOK a4FreeFacts g4SupHi31EqCa30
      (bitOfWire (wire .S1_hi ⟨31, by decide⟩) ^^^
        bitOfWire (wire .S1_ca ⟨30, by decide⟩)) false = true := by
  decide
theorem g4SupHi48EqCb47OK :
    supOK a4FreeFacts g4SupHi48EqCb47
      (bitOfWire (wire .S1_hi ⟨48, by decide⟩) ^^^
        bitOfWire (wire .S1_cb ⟨47, by decide⟩)) false = true := by
  decide

theorem a4_bool_eq_of_xor_eq_false' {a b : Bool} (h : (a ^^ b) = false) : a = b := by
  cases a <;> cases b <;> simp_all

theorem a4_val'_eq_xor {v v' : Valuation} {w : Wire} {b : Bool}
    (h : diffVal v v' w = b) : v' w = (v w ^^ b) := by
  unfold diffVal at h
  rw [← h]
  simp

/-! ## Gate and pin membership facts (kernel `decide`) -/

theorem a4_gate4_mem :
    (⟨wire .S1_hi 30, .xor [wire .S1_lo 30, wire .S2_hi 58]⟩ : Gate) ∈ CutsetCircuit := by
  decide
theorem a4_gate6_mem :
    (⟨wire .S2_hi 11, .xor [wire .S1_ca 46, wire .S1_is 47]⟩ : Gate) ∈ CutsetCircuit := by
  decide
theorem a4_gate7_mem :
    (⟨wire .S1_lo 47, .xor [wire .S1_hi 47, wire .S2_hi 11]⟩ : Gate) ∈ CutsetCircuit := by
  decide
theorem a4_gate13_mem :
    (⟨wire .S1_cb 46, .xor [wire .S1_lo 47, wire .S1_is 30, wire .S1_out 47]⟩ : Gate) ∈
      CutsetCircuit := by
  decide

theorem a4_gate22_mem :
    (⟨wire .S1_ca ⟨30, by decide⟩,
        .maj (wire .S1_ca ⟨29, by decide⟩) (wire .S1_hi ⟨30, by decide⟩)
          (wire .S1_lo ⟨30, by decide⟩)⟩ : Gate) ∈ CutsetCircuit := by
  decide
theorem a4_gate49_mem :
    (⟨wire .S1_cb ⟨47, by decide⟩,
        .maj (wire .S1_cb ⟨46, by decide⟩) (wire .S1_is ⟨30, by decide⟩)
          (wire .S1_lo ⟨47, by decide⟩)⟩ : Gate) ∈ CutsetCircuit := by
  decide

theorem a4_pin13_mem :
    (⟨⟨13, by decide⟩, wire .S2_hi 58⟩ : GuessPin) ∈ guessPins := by decide
theorem a4_pin2_mem :
    (⟨⟨2, by decide⟩, wire .S1_hi 47⟩ : GuessPin) ∈ guessPins := by decide
theorem a4_pin21_mem :
    (⟨⟨21, by decide⟩, wire .S1_ca 46⟩ : GuessPin) ∈ guessPins := by decide
theorem a4_pin28_mem :
    (⟨⟨28, by decide⟩, wire .S1_is 47⟩ : GuessPin) ∈ guessPins := by decide

/-! ## Baseline linear identities -/

theorem baseline_A (v : Valuation) (g : W40)
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    (hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val) :
    (v (wire .S1_hi 30) ^^ v (wire .S1_lo 30)) = aBit g := by
  have h4 := hv _ a4_gate4_mem
  simp [GateOp.eval] at h4
  have hp13 := hp _ a4_pin13_mem
  simp only at hp13
  rw [h4, hp13]
  simp [aBit, bitParity, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

theorem baseline_D (v : Valuation) (g : W40) (o : Output)
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    (hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val)
    (hout47 : v (wire .S1_out 47) = o.1.getLsbD 47) :
    (v (wire .S1_cb 46) ^^ v (wire .S1_is 30)) =
      (dLinBit g ^^ o.1.getLsbD 47) := by
  have h6 := hv _ a4_gate6_mem
  have h7 := hv _ a4_gate7_mem
  have h13 := hv _ a4_gate13_mem
  simp [GateOp.eval] at h6 h7 h13
  have hp2 := hp _ a4_pin2_mem
  have hp21 := hp _ a4_pin21_mem
  have hp28 := hp _ a4_pin28_mem
  simp only at hp2 hp21 hp28
  rw [h13, h7, h6, hp2, hp21, hp28, hout47]
  simp [dLinBit, bitParity, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

/-! ## G4 and its two cover bits -/

theorem cover31_of_G4 (o : Output) (g : W40) (hG : G o g (4 : Fin 10) = true) :
    (wireWord (evalCircuit o (g ^^^ atom 4)) .S1_hi).getLsbD 31 =
      (wireWord (evalCircuit o g) .S1_hi).getLsbD 31 := by
  have h := recovered_flip_of_G hG
  have hh := congrArg (fun s : State => s.hi.getLsbD 31) h
  simpa [flipGuess, recovered] using hh

theorem cover48_of_G4 (o : Output) (g : W40) (hG : G o g (4 : Fin 10) = true) :
    (wireWord (evalCircuit o (g ^^^ atom 4)) .S1_hi).getLsbD 48 =
      (wireWord (evalCircuit o g) .S1_hi).getLsbD 48 := by
  have h := recovered_flip_of_G hG
  have hh := congrArg (fun s : State => s.hi.getLsbD 48) h
  simpa [flipGuess, recovered] using hh

theorem G4_of_cover (o : Output) (g : W40)
    (hc31 : (wireWord (evalCircuit o (g ^^^ atom 4)) .S1_hi).getLsbD 31 =
      (wireWord (evalCircuit o g) .S1_hi).getLsbD 31)
    (hc48 : (wireWord (evalCircuit o (g ^^^ atom 4)) .S1_hi).getLsbD 48 =
      (wireWord (evalCircuit o g) .S1_hi).getLsbD 48) :
    G o g (4 : Fin 10) = true := by
  let v := evalCircuit o g
  let v' := evalCircuit o (g ^^^ atom 4)
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v := evalCircuit_satisfies o g
  have hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v' :=
    evalCircuit_satisfies o (g ^^^ atom 4)
  have hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val := pin_values_of_pinMatch o g
  have hp' : ∀ p ∈ guessPins, v' p.wire = (g ^^^ atom 4).getLsbD p.bit.val :=
    pin_values_of_pinMatch o (g ^^^ atom 4)
  have ho1 : ∀ i : Fin 64, v (wire .S1_out i) = v' (wire .S1_out i) := by
    intro i
    have h1 := wireWord_getLsbD (evalCircuit o g) .S1_out i
    rw [evalCircuit_out1 o g] at h1
    have h2 := wireWord_getLsbD (evalCircuit o (g ^^^ atom 4)) .S1_out i
    rw [evalCircuit_out1 o (g ^^^ atom 4)] at h2
    exact h1.symm.trans h2
  have ho2 : ∀ i : Fin 64, v (wire .S2_out i) = v' (wire .S2_out i) := by
    intro i
    have h1 := wireWord_getLsbD (evalCircuit o g) .S2_out i
    rw [evalCircuit_out2 o g] at h1
    have h2 := wireWord_getLsbD (evalCircuit o (g ^^^ atom 4)) .S2_out i
    rw [evalCircuit_out2 o (g ^^^ atom 4)] at h2
    exact h1.symm.trans h2
  have h31 : v (wire .S1_hi ⟨31, by decide⟩) = v' (wire .S1_hi ⟨31, by decide⟩) := by
    dsimp only [v, v']
    simp only [wire]
    have h1 := wireWord_getLsbD (evalCircuit o (g ^^^ atom 4)) .S1_hi ⟨31, by decide⟩
    have h2 := wireWord_getLsbD (evalCircuit o g) .S1_hi ⟨31, by decide⟩
    rw [← h1, ← h2]
    exact hc31.symm
  have h48 : v (wire .S1_hi ⟨48, by decide⟩) = v' (wire .S1_hi ⟨48, by decide⟩) := by
    dsimp only [v, v']
    simp only [wire]
    have h1 := wireWord_getLsbD (evalCircuit o (g ^^^ atom 4)) .S1_hi ⟨48, by decide⟩
    have h2 := wireWord_getLsbD (evalCircuit o g) .S1_hi ⟨48, by decide⟩
    rw [← h1, ← h2]
    exact hc48.symm
  have hs := a4_state_eq v v' g hv hv' hp hp' ho1 ho2 h31 h48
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
  have hrec : recovered o (g ^^^ atom 4) = recovered o g := by
    unfold recovered
    dsimp only
    rw [hlo, hhi]
  unfold G flipGuess
  simp [hrec]

theorem G4_iff_cover (o : Output) (g : W40) :
    G o g (4 : Fin 10) = true ↔
      ((wireWord (evalCircuit o (g ^^^ atom 4)) .S1_hi).getLsbD 31 =
        (wireWord (evalCircuit o g) .S1_hi).getLsbD 31) ∧
      ((wireWord (evalCircuit o (g ^^^ atom 4)) .S1_hi).getLsbD 48 =
        (wireWord (evalCircuit o g) .S1_hi).getLsbD 48) :=
  ⟨fun h => ⟨cover31_of_G4 o g h, cover48_of_G4 o g h⟩,
   fun h => G4_of_cover o g h.1 h.2⟩

/-! ## The exact atom-4 identity -/

theorem G4_exact_kernel (o : Output) (g : W40) :
    G o g (4 : Fin 10) =
      ((!(aBit g)) && (dLinBit g ^^ o.1.getLsbD 47)) := by
  let v := evalCircuit o g
  let v' := evalCircuit o (g ^^^ atom 4)
  let d := diffVal v v'
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v := evalCircuit_satisfies o g
  have hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v' :=
    evalCircuit_satisfies o (g ^^^ atom 4)
  have hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val := pin_values_of_pinMatch o g
  have hp' : ∀ p ∈ guessPins, v' p.wire = (g ^^^ atom 4).getLsbD p.bit.val :=
    pin_values_of_pinMatch o (g ^^^ atom 4)
  have ho1 : ∀ i : Fin 64, v (wire .S1_out i) = v' (wire .S1_out i) := by
    intro i
    have h1 := wireWord_getLsbD (evalCircuit o g) .S1_out i
    rw [evalCircuit_out1 o g] at h1
    have h2 := wireWord_getLsbD (evalCircuit o (g ^^^ atom 4)) .S1_out i
    rw [evalCircuit_out1 o (g ^^^ atom 4)] at h2
    exact h1.symm.trans h2
  have ho2 : ∀ i : Fin 64, v (wire .S2_out i) = v' (wire .S2_out i) := by
    intro i
    have h1 := wireWord_getLsbD (evalCircuit o g) .S2_out i
    rw [evalCircuit_out2 o g] at h1
    have h2 := wireWord_getLsbD (evalCircuit o (g ^^^ atom 4)) .S2_out i
    rw [evalCircuit_out2 o (g ^^^ atom 4)] at h2
    exact h1.symm.trans h2
  have hsem := a4Free_facts_hold v v' g hv hv' hp hp' ho1 ho2
  have hca29 : d (wire .S1_ca ⟨29, by decide⟩) = true := by
    have h := supOK_sound d a4FreeFacts g4SupCa29
      (bitOfWire (wire .S1_ca ⟨29, by decide⟩)) true g4SupCa29OK
      (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hhi30 : d (wire .S1_hi ⟨30, by decide⟩) = false := by
    have h := supOK_sound d a4FreeFacts g4SupHi30
      (bitOfWire (wire .S1_hi ⟨30, by decide⟩)) false g4SupHi30OK
      (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hlo30 : d (wire .S1_lo ⟨30, by decide⟩) = false := by
    have h := supOK_sound d a4FreeFacts g4SupLo30
      (bitOfWire (wire .S1_lo ⟨30, by decide⟩)) false g4SupLo30OK
      (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hcb30 : d (wire .S1_cb ⟨30, by decide⟩) = false := by
    have h := supOK_sound d a4FreeFacts g4SupCb30
      (bitOfWire (wire .S1_cb ⟨30, by decide⟩)) false g4SupCb30OK
      (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hcb46 : d (wire .S1_cb ⟨46, by decide⟩) = true := by
    have h := supOK_sound d a4FreeFacts g4SupCb46
      (bitOfWire (wire .S1_cb ⟨46, by decide⟩)) true g4SupCb46OK
      (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have his30 : d (wire .S1_is ⟨30, by decide⟩) = true := by
    have h := supOK_sound d a4FreeFacts g4SupIs30
      (bitOfWire (wire .S1_is ⟨30, by decide⟩)) true g4SupIs30OK
      (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hlo47 : d (wire .S1_lo ⟨47, by decide⟩) = false := by
    have h := supOK_sound d a4FreeFacts g4SupLo47
      (bitOfWire (wire .S1_lo ⟨47, by decide⟩)) false g4SupLo47OK
      (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hhi31_eq : d (wire .S1_hi ⟨31, by decide⟩) = d (wire .S1_ca ⟨30, by decide⟩) := by
    have h := supOK_sound d a4FreeFacts g4SupHi31EqCa30
      (bitOfWire (wire .S1_hi ⟨31, by decide⟩) ^^^
        bitOfWire (wire .S1_ca ⟨30, by decide⟩)) false g4SupHi31EqCa30OK
      (fun j hj _ => hsem j hj)
    rw [wireParity_xor, wireParity_bitOfWire, wireParity_bitOfWire] at h
    exact a4_bool_eq_of_xor_eq_false' h
  have hhi48_eq : d (wire .S1_hi ⟨48, by decide⟩) = d (wire .S1_cb ⟨47, by decide⟩) := by
    have h := supOK_sound d a4FreeFacts g4SupHi48EqCb47
      (bitOfWire (wire .S1_hi ⟨48, by decide⟩) ^^^
        bitOfWire (wire .S1_cb ⟨47, by decide⟩)) false g4SupHi48EqCb47OK
      (fun j hj _ => hsem j hj)
    rw [wireParity_xor, wireParity_bitOfWire, wireParity_bitOfWire] at h
    exact a4_bool_eq_of_xor_eq_false' h
  have hout47 : v (wire .S1_out 47) = o.1.getLsbD 47 := by
    have h := wireWord_getLsbD (evalCircuit o g) .S1_out 47
    rw [evalCircuit_out1 o g] at h
    exact h.symm
  have hBD' : (v (wire .S1_cb ⟨46, by decide⟩) ^^ v (wire .S1_is ⟨30, by decide⟩)) =
      (dLinBit g ^^ o.1.getLsbD 47) := baseline_D v g o hv hp hout47
  have hca29' : v' (wire .S1_ca ⟨29, by decide⟩) =
      (v (wire .S1_ca ⟨29, by decide⟩) ^^ true) := a4_val'_eq_xor hca29
  have hhi30' : v' (wire .S1_hi ⟨30, by decide⟩) =
      (v (wire .S1_hi ⟨30, by decide⟩) ^^ false) := a4_val'_eq_xor hhi30
  have hlo30' : v' (wire .S1_lo ⟨30, by decide⟩) =
      (v (wire .S1_lo ⟨30, by decide⟩) ^^ false) := a4_val'_eq_xor hlo30
  have hcb46' : v' (wire .S1_cb ⟨46, by decide⟩) =
      (v (wire .S1_cb ⟨46, by decide⟩) ^^ true) := a4_val'_eq_xor hcb46
  have his30' : v' (wire .S1_is ⟨30, by decide⟩) =
      (v (wire .S1_is ⟨30, by decide⟩) ^^ true) := a4_val'_eq_xor his30
  have hlo47' : v' (wire .S1_lo ⟨47, by decide⟩) =
      (v (wire .S1_lo ⟨47, by decide⟩) ^^ false) := a4_val'_eq_xor hlo47
  have hg22v := hv _ a4_gate22_mem
  have hg22v' := hv' _ a4_gate22_mem
  simp only [GateOp.eval, maj3] at hg22v hg22v'
  have hca30_der : d (wire .S1_ca ⟨30, by decide⟩) =
      (v (wire .S1_hi ⟨30, by decide⟩) ^^ v (wire .S1_lo ⟨30, by decide⟩)) := by
    unfold d diffVal
    rw [hg22v, hg22v', hca29', hhi30', hlo30']
    cases v (wire .S1_ca ⟨29, by decide⟩) <;>
      cases v (wire .S1_hi ⟨30, by decide⟩) <;>
      cases v (wire .S1_lo ⟨30, by decide⟩) <;> rfl
  have hca30A : d (wire .S1_ca ⟨30, by decide⟩) = aBit g := by
    rw [hca30_der]
    exact baseline_A v g hv hp
  have hd31 : d (wire .S1_hi ⟨31, by decide⟩) = aBit g := by
    rw [hhi31_eq, hca30A]
  have hg49v := hv _ a4_gate49_mem
  have hg49v' := hv' _ a4_gate49_mem
  simp only [GateOp.eval, maj3] at hg49v hg49v'
  have hcb47_der : d (wire .S1_cb ⟨47, by decide⟩) =
      (v (wire .S1_cb ⟨46, by decide⟩) ^^ v (wire .S1_is ⟨30, by decide⟩) ^^ true) := by
    unfold d diffVal
    rw [hg49v, hg49v', hcb46', his30', hlo47']
    cases v (wire .S1_cb ⟨46, by decide⟩) <;>
      cases v (wire .S1_is ⟨30, by decide⟩) <;>
      cases v (wire .S1_lo ⟨47, by decide⟩) <;> rfl
  have hcb47D : d (wire .S1_cb ⟨47, by decide⟩) =
      ((dLinBit g ^^ o.1.getLsbD 47) ^^ true) := by
    rw [hcb47_der, hBD']
  have hd48 : d (wire .S1_hi ⟨48, by decide⟩) =
      ((dLinBit g ^^ o.1.getLsbD 47) ^^ true) := by
    rw [hhi48_eq, hcb47D]
  apply Bool.eq_iff_iff.mpr
  rw [G4_iff_cover]
  have e1 : (wireWord (evalCircuit o (g ^^^ atom 4)) .S1_hi).getLsbD 31 =
      v' (wire .S1_hi ⟨31, by decide⟩) := by
    have h := wireWord_getLsbD (evalCircuit o (g ^^^ atom 4)) .S1_hi ⟨31, by decide⟩
    simpa [v', v, wire] using h
  have e2 : (wireWord (evalCircuit o g) .S1_hi).getLsbD 31 =
      v (wire .S1_hi ⟨31, by decide⟩) := by
    have h := wireWord_getLsbD (evalCircuit o g) .S1_hi ⟨31, by decide⟩
    simpa [v', v, wire] using h
  have e3 : (wireWord (evalCircuit o (g ^^^ atom 4)) .S1_hi).getLsbD 48 =
      v' (wire .S1_hi ⟨48, by decide⟩) := by
    have h := wireWord_getLsbD (evalCircuit o (g ^^^ atom 4)) .S1_hi ⟨48, by decide⟩
    simpa [v', v, wire] using h
  have e4 : (wireWord (evalCircuit o g) .S1_hi).getLsbD 48 =
      v (wire .S1_hi ⟨48, by decide⟩) := by
    have h := wireWord_getLsbD (evalCircuit o g) .S1_hi ⟨48, by decide⟩
    simpa [v', v, wire] using h
  rw [e1, e2, e3, e4]
  unfold d diffVal at hd31 hd48
  have hE31 : (v' (wire .S1_hi ⟨31, by decide⟩) = v (wire .S1_hi ⟨31, by decide⟩)) ↔
      (!(aBit g)) = true := by
    rw [← hd31]
    cases v (wire .S1_hi ⟨31, by decide⟩) <;>
      cases v' (wire .S1_hi ⟨31, by decide⟩) <;> simp
  have hE48 : (v' (wire .S1_hi ⟨48, by decide⟩) = v (wire .S1_hi ⟨48, by decide⟩)) ↔
      (dLinBit g ^^ o.1.getLsbD 47) = true := by
    have h1 := congrArg (fun b : Bool => b ^^ true) hd48
    have hD' : (dLinBit g ^^ o.1.getLsbD 47) =
        ((v (wire .S1_hi ⟨48, by decide⟩) ^^ v' (wire .S1_hi ⟨48, by decide⟩)) ^^ true) := by
      simpa [Bool.xor_assoc] using h1.symm
    rw [hD']
    cases v (wire .S1_hi ⟨48, by decide⟩) <;>
      cases v' (wire .S1_hi ⟨48, by decide⟩) <;> simp
  rw [hE31, hE48]
  simp

theorem G4_exact_kernel_compat (o : Output) (g : W40) :
    G o g (4 : Fin 10) = ((!(typeOf o g).A) && (typeOf o g).D) := by
  rw [G4_exact_kernel]
  simp [typeOf]

end XSinV.Opt.KActivityKernel
