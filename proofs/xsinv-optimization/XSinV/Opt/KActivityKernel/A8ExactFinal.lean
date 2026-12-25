import XSinV.Opt.KActivityKernel.A8ExactKernel

/-!
# Kernel-only proof of the atom-8 activity identity

The cover-based closure (`A8CoverSem.lean`) proves that `G8` is equivalent to
equality of the two cover bits `S1_lo[33]` and `S1_hi[32]`.  The no-cover
51-fact closure certificate plus the linearizations in `A8FreeData.lean` then
give the majority-derivative chain that collapses those two bit equalities to
`(!C) && (q2 xor q0)`.
-/

namespace XSinV.Opt.KActivityKernel

open XSinV

set_option maxRecDepth 1000000

theorem coverLo33_of_G8 (o : Output) (g : W40) (hG : G o g (8 : Fin 10) = true) :
    (wireWord (evalCircuit o (g ^^^ atom 8)) .S1_lo).getLsbD 33 =
      (wireWord (evalCircuit o g) .S1_lo).getLsbD 33 := by
  have h := recovered_flip_of_G hG
  have hh := congrArg (fun s : State => s.lo.getLsbD 33) h
  simpa [flipGuess, recovered] using hh

theorem coverHi32_of_G8 (o : Output) (g : W40) (hG : G o g (8 : Fin 10) = true) :
    (wireWord (evalCircuit o (g ^^^ atom 8)) .S1_hi).getLsbD 32 =
      (wireWord (evalCircuit o g) .S1_hi).getLsbD 32 := by
  have h := recovered_flip_of_G hG
  have hh := congrArg (fun s : State => s.hi.getLsbD 32) h
  simpa [flipGuess, recovered] using hh

theorem G8_of_cover (o : Output) (g : W40)
    (hc31 : (wireWord (evalCircuit o (g ^^^ atom 8)) .S1_lo).getLsbD 33 =
      (wireWord (evalCircuit o g) .S1_lo).getLsbD 33)
    (hc48 : (wireWord (evalCircuit o (g ^^^ atom 8)) .S1_hi).getLsbD 32 =
      (wireWord (evalCircuit o g) .S1_hi).getLsbD 32) :
    G o g (8 : Fin 10) = true := by
  let v := evalCircuit o g
  let v' := evalCircuit o (g ^^^ atom 8)
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v := evalCircuit_satisfies o g
  have hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v' :=
    evalCircuit_satisfies o (g ^^^ atom 8)
  have hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val := pin_values_of_pinMatch o g
  have hp' : ∀ p ∈ guessPins, v' p.wire = (g ^^^ atom 8).getLsbD p.bit.val :=
    pin_values_of_pinMatch o (g ^^^ atom 8)
  have ho1 : ∀ i : Fin 64, v (wire .S1_out i) = v' (wire .S1_out i) := by
    intro i
    have h1 := wireWord_getLsbD (evalCircuit o g) .S1_out i
    rw [evalCircuit_out1 o g] at h1
    have h2 := wireWord_getLsbD (evalCircuit o (g ^^^ atom 8)) .S1_out i
    rw [evalCircuit_out1 o (g ^^^ atom 8)] at h2
    exact h1.symm.trans h2
  have ho2 : ∀ i : Fin 64, v (wire .S2_out i) = v' (wire .S2_out i) := by
    intro i
    have h1 := wireWord_getLsbD (evalCircuit o g) .S2_out i
    rw [evalCircuit_out2 o g] at h1
    have h2 := wireWord_getLsbD (evalCircuit o (g ^^^ atom 8)) .S2_out i
    rw [evalCircuit_out2 o (g ^^^ atom 8)] at h2
    exact h1.symm.trans h2
  have h31 : v (wire .S1_lo ⟨33, by decide⟩) = v' (wire .S1_lo ⟨33, by decide⟩) := by
    dsimp only [v, v']
    simp only [wire]
    have h1 := wireWord_getLsbD (evalCircuit o (g ^^^ atom 8)) .S1_lo ⟨33, by decide⟩
    have h2 := wireWord_getLsbD (evalCircuit o g) .S1_lo ⟨33, by decide⟩
    rw [← h1, ← h2]
    exact hc31.symm
  have h48 : v (wire .S1_hi ⟨32, by decide⟩) = v' (wire .S1_hi ⟨32, by decide⟩) := by
    dsimp only [v, v']
    simp only [wire]
    have h1 := wireWord_getLsbD (evalCircuit o (g ^^^ atom 8)) .S1_hi ⟨32, by decide⟩
    have h2 := wireWord_getLsbD (evalCircuit o g) .S1_hi ⟨32, by decide⟩
    rw [← h1, ← h2]
    exact hc48.symm
  have hs := a8_state_eq v v' g hv hv' hp hp' ho1 ho2 h31 h48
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
  have hrec : recovered o (g ^^^ atom 8) = recovered o g := by
    unfold recovered
    dsimp only
    rw [hlo, hhi]
  unfold G flipGuess
  simp [hrec]

theorem G8_iff_cover (o : Output) (g : W40) :
    G o g (8 : Fin 10) = true ↔
      ((wireWord (evalCircuit o (g ^^^ atom 8)) .S1_lo).getLsbD 33 =
        (wireWord (evalCircuit o g) .S1_lo).getLsbD 33) ∧
      ((wireWord (evalCircuit o (g ^^^ atom 8)) .S1_hi).getLsbD 32 =
        (wireWord (evalCircuit o g) .S1_hi).getLsbD 32) :=
  ⟨fun h => ⟨coverLo33_of_G8 o g h, coverHi32_of_G8 o g h⟩,
   fun h => G8_of_cover o g h.1 h.2⟩

/-! ## The exact atom-8 identity -/


theorem G8_exact_kernel (o : Output) (g : W40) :
    G o g (8 : Fin 10) =
      ((!(bitParity g [11, 15] ^^ o.1.getLsbD 30)) &&
        (bitParity g [24, 31] ^^ bitParity g [16])) := by
  let v := evalCircuit o g
  let v' := evalCircuit o (g ^^^ atom 8)
  let d := diffVal v v'
  let Cexpr : Bool := bitParity g [11, 15] ^^ o.1.getLsbD 30
  let Qexpr : Bool := bitParity g [24, 31] ^^ bitParity g [16]
  change G o g (8 : Fin 10) = ((!(Cexpr)) && Qexpr)
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v := evalCircuit_satisfies o g
  have hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v' :=
    evalCircuit_satisfies o (g ^^^ atom 8)
  have hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val := pin_values_of_pinMatch o g
  have hp' : ∀ p ∈ guessPins, v' p.wire = (g ^^^ atom 8).getLsbD p.bit.val :=
    pin_values_of_pinMatch o (g ^^^ atom 8)
  have ho1 : ∀ i : Fin 64, v (wire .S1_out i) = v' (wire .S1_out i) := by
    intro i
    have h1 := wireWord_getLsbD (evalCircuit o g) .S1_out i
    rw [evalCircuit_out1 o g] at h1
    have h2 := wireWord_getLsbD (evalCircuit o (g ^^^ atom 8)) .S1_out i
    rw [evalCircuit_out1 o (g ^^^ atom 8)] at h2
    exact h1.symm.trans h2
  have ho2 : ∀ i : Fin 64, v (wire .S2_out i) = v' (wire .S2_out i) := by
    intro i
    have h1 := wireWord_getLsbD (evalCircuit o g) .S2_out i
    rw [evalCircuit_out2 o g] at h1
    have h2 := wireWord_getLsbD (evalCircuit o (g ^^^ atom 8)) .S2_out i
    rw [evalCircuit_out2 o (g ^^^ atom 8)] at h2
    exact h1.symm.trans h2
  have hsem := a8Free_facts_hold v v' g hv hv' hp hp' ho1 ho2
  have hca12 : d (wire .S1_ca ⟨12, by decide⟩) = true := by
    have h := supOK_sound d a8FreeFacts g8SupCa12 (bitOfWire (wire .S1_ca ⟨12, by decide⟩)) true g8SupCa12OK (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have his13 : d (wire .S1_is ⟨13, by decide⟩) = true := by
    have h := supOK_sound d a8FreeFacts g8SupIs13 (bitOfWire (wire .S1_is ⟨13, by decide⟩)) true g8SupIs13OK (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have his14 : d (wire .S1_is ⟨14, by decide⟩) = true := by
    have h := supOK_sound d a8FreeFacts g8SupIs14 (bitOfWire (wire .S1_is ⟨14, by decide⟩)) true g8SupIs14OK (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hcb29 : d (wire .S1_cb ⟨29, by decide⟩) = true := by
    have h := supOK_sound d a8FreeFacts g8SupCb29 (bitOfWire (wire .S1_cb ⟨29, by decide⟩)) true g8SupCb29OK (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hlo30 : d (wire .S1_lo ⟨30, by decide⟩) = false := by
    have h := supOK_sound d a8FreeFacts g8SupLo30 (bitOfWire (wire .S1_lo ⟨30, by decide⟩)) false g8SupLo30OK (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hca14 : d (wire .S1_ca ⟨14, by decide⟩) = false := by
    have h := supOK_sound d a8FreeFacts g8SupCa14 (bitOfWire (wire .S1_ca ⟨14, by decide⟩)) false g8SupCa14OK (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have his15 : d (wire .S1_is ⟨15, by decide⟩) = false := by
    have h := supOK_sound d a8FreeFacts g8SupIs15 (bitOfWire (wire .S1_is ⟨15, by decide⟩)) false g8SupIs15OK (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hS2ca15 : d (wire .S2_ca ⟨15, by decide⟩) = false := by
    have h := supOK_sound d a8FreeFacts g8SupS2Ca15 (bitOfWire (wire .S2_ca ⟨15, by decide⟩)) false g8SupS2Ca15OK (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hS2cb32 : d (wire .S2_cb ⟨32, by decide⟩) = false := by
    have h := supOK_sound d a8FreeFacts g8SupS2Cb32 (bitOfWire (wire .S2_cb ⟨32, by decide⟩)) false g8SupS2Cb32OK (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hS2cb16 : d (wire .S2_cb ⟨16, by decide⟩) = false := by
    have h := supOK_sound d a8FreeFacts g8SupS2Cb16 (bitOfWire (wire .S2_cb ⟨16, by decide⟩)) false g8SupS2Cb16OK (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hout31 : d (wire .S1_out ⟨31, by decide⟩) = false := by
    have h := supOK_sound d a8FreeFacts g8SupOut31 (bitOfWire (wire .S1_out ⟨31, by decide⟩)) false g8SupOut31OK (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hout32 : d (wire .S1_out ⟨32, by decide⟩) = false := by
    have h := supOK_sound d a8FreeFacts g8SupOut32 (bitOfWire (wire .S1_out ⟨32, by decide⟩)) false g8SupOut32OK (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hout33 : d (wire .S1_out ⟨33, by decide⟩) = false := by
    have h := supOK_sound d a8FreeFacts g8SupOut33 (bitOfWire (wire .S1_out ⟨33, by decide⟩)) false g8SupOut33OK (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hS2out33 : d (wire .S2_out ⟨33, by decide⟩) = false := by
    have h := supOK_sound d a8FreeFacts g8SupS2Out33 (bitOfWire (wire .S2_out ⟨33, by decide⟩)) false g8SupS2Out33OK (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hS2out17 : d (wire .S2_out ⟨17, by decide⟩) = false := by
    have h := supOK_sound d a8FreeFacts g8SupS2Out17 (bitOfWire (wire .S2_out ⟨17, by decide⟩)) false g8SupS2Out17OK (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hpin12 : d (wire .S2_hi ⟨60, by decide⟩) = false := by
    have h := supOK_sound d a8FreeFacts g8SupPin12 (bitOfWire (wire .S2_hi ⟨60, by decide⟩)) false g8SupPin12OK (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hpin14 : d (wire .S2_hi ⟨45, by decide⟩) = false := by
    have h := supOK_sound d a8FreeFacts g8SupPin14 (bitOfWire (wire .S2_hi ⟨45, by decide⟩)) false g8SupPin14OK (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hpin20 : d (wire .S2_hi ⟨0, by decide⟩) = false := by
    have h := supOK_sound d a8FreeFacts g8SupPin20 (bitOfWire (wire .S2_hi ⟨0, by decide⟩)) false g8SupPin20OK (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hpin32 : d (wire .S1_is ⟨0, by decide⟩) = false := by
    have h := supOK_sound d a8FreeFacts g8SupPin32 (bitOfWire (wire .S1_is ⟨0, by decide⟩)) false g8SupPin32OK (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hpin15 : d (wire .S2_hi ⟨43, by decide⟩) = false := by
    have h := supOK_sound d a8FreeFacts g8SupPin15 (bitOfWire (wire .S2_hi ⟨43, by decide⟩)) false g8SupPin15OK (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hpin18 : d (wire .S2_hi ⟨16, by decide⟩) = false := by
    have h := supOK_sound d a8FreeFacts g8SupPin18 (bitOfWire (wire .S2_hi ⟨16, by decide⟩)) false g8SupPin18OK (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hpin9 : d (wire .S2_lo ⟨33, by decide⟩) = false := by
    have h := supOK_sound d a8FreeFacts g8SupPin9 (bitOfWire (wire .S2_lo ⟨33, by decide⟩)) false g8SupPin9OK (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hpin16 : d (wire .S2_hi ⟨41, by decide⟩) = false := by
    have h := supOK_sound d a8FreeFacts g8SupPin16 (bitOfWire (wire .S2_hi ⟨41, by decide⟩)) false g8SupPin16OK (fun j hj _ => hsem j hj)
    rw [wireParity_bitOfWire] at h
    exact h
  have hout30 : v (wire .S1_out 30) = o.1.getLsbD 30 := by
    have h := wireWord_getLsbD (evalCircuit o g) .S1_out 30
    rw [evalCircuit_out1 o g] at h
    exact h.symm
  have hCbase : (v (wire .S1_cb ⟨29, by decide⟩) ^^ v (wire .S1_is ⟨13, by decide⟩)) = Cexpr :=
    baseline_C v g o hv hp hout30
  have hdcb30 : d (wire .S1_cb ⟨30, by decide⟩) = (Cexpr ^^ true) := by
    have hgv := hv _ a8_gate38_mem
    have hgv' := hv' _ a8_gate38_mem
    simp only [GateOp.eval, maj3] at hgv hgv'
    have h1 : v' (wire .S1_cb ⟨29, by decide⟩) =
        (v (wire .S1_cb ⟨29, by decide⟩) ^^ true) := a8_val'_eq_xor hcb29
    have h2 : v' (wire .S1_is ⟨13, by decide⟩) =
        (v (wire .S1_is ⟨13, by decide⟩) ^^ true) := a8_val'_eq_xor his13
    have h3 : v' (wire .S1_lo ⟨30, by decide⟩) =
        (v (wire .S1_lo ⟨30, by decide⟩) ^^ false) := a8_val'_eq_xor hlo30
    unfold d diffVal
    rw [hgv, hgv', h1, h2, h3]
    rw [← hCbase]
    cases v (wire .S1_cb ⟨29, by decide⟩) <;> cases v (wire .S1_is ⟨13, by decide⟩) <;>
      cases v (wire .S1_lo ⟨30, by decide⟩) <;> rfl
  have hLo31 : d (wire .S1_lo ⟨31, by decide⟩) = Cexpr := by
    have h := supOK_sound d a8FreeFacts g8SupLinLo31
      (bitOfWire (wire .S1_lo ⟨31, by decide⟩) ^^^ bitOfWire (wire .S1_is ⟨14, by decide⟩) ^^^
        bitOfWire (wire .S1_out ⟨31, by decide⟩) ^^^ bitOfWire (wire .S1_cb ⟨30, by decide⟩))
      false g8SupLinLo31OK (fun j hj _ => hsem j hj)
    simp only [wireParity_xor, wireParity_bitOfWire] at h
    rw [his14, hout31, hdcb30] at h
    simp only [Bool.xor_assoc, Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor] at h
    cases hC : Cexpr <;> cases hd : d (wire .S1_lo ⟨31, by decide⟩) <;> simp_all

  have hHi32 : d (wire .S1_hi ⟨32, by decide⟩) = d (wire .S1_cb ⟨31, by decide⟩) := by
    have h := supOK_sound d a8FreeFacts g8SupLinHi32
      (bitOfWire (wire .S1_hi ⟨32, by decide⟩) ^^^ bitOfWire (wire .S1_cb ⟨31, by decide⟩) ^^^
        bitOfWire (wire .S2_hi ⟨60, by decide⟩) ^^^ bitOfWire (wire .S2_hi ⟨43, by decide⟩) ^^^
        bitOfWire (wire .S1_out ⟨32, by decide⟩) ^^^ bitOfWire (wire .S1_ca ⟨14, by decide⟩))
      false g8SupLinHi32OK (fun j hj _ => hsem j hj)
    simp only [wireParity_xor, wireParity_bitOfWire] at h
    rw [hpin12, hpin15, hout32, hca14] at h
    simp only [Bool.xor_false, Bool.false_xor] at h
    exact a8_bool_eq_of_xor_eq_false' h
  have hLo32 : d (wire .S1_lo ⟨32, by decide⟩) = d (wire .S1_cb ⟨31, by decide⟩) := by
    have h := supOK_sound d a8FreeFacts g8SupLinLo32
      (bitOfWire (wire .S1_lo ⟨32, by decide⟩) ^^^ bitOfWire (wire .S1_cb ⟨31, by decide⟩) ^^^
        bitOfWire (wire .S1_out ⟨32, by decide⟩) ^^^ bitOfWire (wire .S2_hi ⟨43, by decide⟩) ^^^
        bitOfWire (wire .S1_ca ⟨14, by decide⟩))
      false g8SupLinLo32OK (fun j hj _ => hsem j hj)
    simp only [wireParity_xor, wireParity_bitOfWire] at h
    rw [hout32, hpin15, hca14] at h
    simp only [Bool.xor_false, Bool.false_xor] at h
    exact a8_bool_eq_of_xor_eq_false' h
  have hLo15 : d (wire .S1_lo ⟨15, by decide⟩) = d (wire .S1_cb ⟨31, by decide⟩) := by
    have h := supOK_sound d a8FreeFacts g8SupLinLo15
      (bitOfWire (wire .S1_lo ⟨15, by decide⟩) ^^^ bitOfWire (wire .S2_hi ⟨43, by decide⟩) ^^^
        bitOfWire (wire .S2_hi ⟨45, by decide⟩) ^^^ bitOfWire (wire .S2_out ⟨17, by decide⟩) ^^^
        bitOfWire (wire .S1_ca ⟨14, by decide⟩) ^^^ bitOfWire (wire .S1_cb ⟨31, by decide⟩) ^^^
        bitOfWire (wire .S2_hi ⟨0, by decide⟩) ^^^ bitOfWire (wire .S2_cb ⟨16, by decide⟩) ^^^
        bitOfWire (wire .S1_out ⟨32, by decide⟩) ^^^ bitOfWire (wire .S1_is ⟨0, by decide⟩))
      false g8SupLinLo15OK (fun j hj _ => hsem j hj)
    simp only [wireParity_xor, wireParity_bitOfWire] at h
    rw [hpin15, hpin14, hS2out17, hca14, hpin20, hS2cb16, hout32, hpin32] at h
    simp only [Bool.xor_false, Bool.false_xor] at h
    exact a8_bool_eq_of_xor_eq_false' h
  have hHi15 : d (wire .S1_hi ⟨15, by decide⟩) = d (wire .S1_cb ⟨31, by decide⟩) := by
    have h := supOK_sound d a8FreeFacts g8SupLinHi15
      (bitOfWire (wire .S1_hi ⟨15, by decide⟩) ^^^ bitOfWire (wire .S2_out ⟨17, by decide⟩) ^^^
        bitOfWire (wire .S2_hi ⟨45, by decide⟩) ^^^ bitOfWire (wire .S1_ca ⟨14, by decide⟩) ^^^
        bitOfWire (wire .S1_cb ⟨31, by decide⟩) ^^^ bitOfWire (wire .S2_hi ⟨0, by decide⟩) ^^^
        bitOfWire (wire .S2_cb ⟨16, by decide⟩) ^^^ bitOfWire (wire .S1_out ⟨32, by decide⟩) ^^^
        bitOfWire (wire .S1_is ⟨0, by decide⟩))
      false g8SupLinHi15OK (fun j hj _ => hsem j hj)
    simp only [wireParity_xor, wireParity_bitOfWire] at h
    rw [hS2out17, hpin14, hca14, hpin20, hS2cb16, hout32, hpin32] at h
    simp only [Bool.xor_false, Bool.false_xor] at h
    exact a8_bool_eq_of_xor_eq_false' h

  have hdcb31 : d (wire .S1_cb ⟨31, by decide⟩) =
      (true ^^ v (wire .S1_cb ⟨30, by decide⟩) ^^ v (wire .S1_is ⟨14, by decide⟩) ^^
        (v (wire .S1_cb ⟨30, by decide⟩) && Cexpr) ^^
        (v (wire .S1_lo ⟨31, by decide⟩) && Cexpr)) := by
    have hgv := hv _ a8_gate43_mem
    have hgv' := hv' _ a8_gate43_mem
    simp only [GateOp.eval, maj3] at hgv hgv'
    have h1 : v' (wire .S1_cb ⟨30, by decide⟩) =
        (v (wire .S1_cb ⟨30, by decide⟩) ^^ (Cexpr ^^ true)) := a8_val'_eq_xor hdcb30
    have h2 : v' (wire .S1_is ⟨14, by decide⟩) =
        (v (wire .S1_is ⟨14, by decide⟩) ^^ true) := a8_val'_eq_xor his14
    have h3 : v' (wire .S1_lo ⟨31, by decide⟩) =
        (v (wire .S1_lo ⟨31, by decide⟩) ^^ Cexpr) := a8_val'_eq_xor hLo31
    unfold d diffVal
    rw [hgv, hgv', h1, h2, h3]
    cases v (wire .S1_cb ⟨30, by decide⟩) <;> cases v (wire .S1_is ⟨14, by decide⟩) <;>
      cases v (wire .S1_lo ⟨31, by decide⟩) <;> cases Cexpr <;> rfl
  have hLo33 : d (wire .S1_lo ⟨33, by decide⟩) =
      (Cexpr ^^ (d (wire .S1_ca ⟨15, by decide⟩) ^^ d (wire .S1_cb ⟨32, by decide⟩))) := by
    have h := supOK_sound d a8FreeFacts g8SupLinLo33
      (bitOfWire (wire .S1_lo ⟨33, by decide⟩) ^^^ bitOfWire (wire .S1_is ⟨14, by decide⟩) ^^^
        bitOfWire (wire .S2_hi ⟨16, by decide⟩) ^^^ bitOfWire (wire .S1_ca ⟨15, by decide⟩) ^^^
        bitOfWire (wire .S2_out ⟨33, by decide⟩) ^^^ bitOfWire (wire .S1_cb ⟨30, by decide⟩) ^^^
        bitOfWire (wire .S2_ca ⟨15, by decide⟩) ^^^ bitOfWire (wire .S1_cb ⟨32, by decide⟩) ^^^
        bitOfWire (wire .S1_out ⟨33, by decide⟩) ^^^ bitOfWire (wire .S2_lo ⟨33, by decide⟩) ^^^
        bitOfWire (wire .S2_cb ⟨32, by decide⟩) ^^^ bitOfWire (wire .S1_out ⟨31, by decide⟩))
      false g8SupLinLo33OK (fun j hj _ => hsem j hj)
    simp only [wireParity_xor, wireParity_bitOfWire] at h
    rw [his14, hpin18, hS2out33, hdcb30, hS2ca15, hout33, hpin9, hS2cb32, hout31] at h
    simp only [Bool.xor_true, Bool.xor_false, Bool.false_xor, Bool.true_xor] at h
    cases hC : Cexpr <;> cases hca : d (wire .S1_ca ⟨15, by decide⟩) <;>
      cases hcb : d (wire .S1_cb ⟨32, by decide⟩) <;>
      cases hlo : d (wire .S1_lo ⟨33, by decide⟩) <;> simp_all
  have hca15 : d (wire .S1_ca ⟨15, by decide⟩) =
      (d (wire .S1_cb ⟨31, by decide⟩) &&
        (v (wire .S1_hi ⟨15, by decide⟩) ^^ v (wire .S1_lo ⟨15, by decide⟩) ^^ true)) := by
    have hgv := hv _ a8_gate76_mem
    have hgv' := hv' _ a8_gate76_mem
    simp only [GateOp.eval, maj3] at hgv hgv'
    have h1 : v' (wire .S1_ca ⟨14, by decide⟩) =
        (v (wire .S1_ca ⟨14, by decide⟩) ^^ false) := a8_val'_eq_xor hca14
    have h2 : v' (wire .S1_hi ⟨15, by decide⟩) =
        (v (wire .S1_hi ⟨15, by decide⟩) ^^ d (wire .S1_cb ⟨31, by decide⟩)) :=
      a8_val'_eq_xor hHi15
    have h3 : v' (wire .S1_lo ⟨15, by decide⟩) =
        (v (wire .S1_lo ⟨15, by decide⟩) ^^ d (wire .S1_cb ⟨31, by decide⟩)) :=
      a8_val'_eq_xor hLo15
    unfold d diffVal
    rw [hgv, hgv', h1, h2, h3]
    unfold d diffVal
    cases v (wire .S1_cb ⟨31, by decide⟩) <;> cases v' (wire .S1_cb ⟨31, by decide⟩) <;>
      cases v (wire .S1_ca ⟨14, by decide⟩) <;>
      cases v (wire .S1_hi ⟨15, by decide⟩) <;> cases v (wire .S1_lo ⟨15, by decide⟩) <;> rfl
  have hcb32 : d (wire .S1_cb ⟨32, by decide⟩) =
      (d (wire .S1_cb ⟨31, by decide⟩) &&
        (v (wire .S1_out ⟨32, by decide⟩) ^^ v (wire .S2_hi ⟨43, by decide⟩) ^^
          v (wire .S1_ca ⟨14, by decide⟩) ^^ true)) := by
    have hgv := hv _ a8_gate48_mem
    have hgv' := hv' _ a8_gate48_mem
    simp only [GateOp.eval, maj3] at hgv hgv'
    have h1 : v' (wire .S1_cb ⟨31, by decide⟩) =
        (v (wire .S1_cb ⟨31, by decide⟩) ^^ d (wire .S1_cb ⟨31, by decide⟩)) :=
      a8_val'_eq_xor rfl
    have h2 : v' (wire .S1_is ⟨15, by decide⟩) =
        (v (wire .S1_is ⟨15, by decide⟩) ^^ false) := a8_val'_eq_xor his15
    have h3 : v' (wire .S1_lo ⟨32, by decide⟩) =
        (v (wire .S1_lo ⟨32, by decide⟩) ^^ d (wire .S1_cb ⟨31, by decide⟩)) :=
      a8_val'_eq_xor hLo32
    unfold d diffVal
    rw [hgv, hgv', h1, h2, h3]
    unfold d diffVal
    have hbase : (v (wire .S1_cb ⟨31, by decide⟩) ^^ v (wire .S1_lo ⟨32, by decide⟩)) =
        (v (wire .S1_out ⟨32, by decide⟩) ^^
          (v (wire .S2_hi ⟨43, by decide⟩) ^^ v (wire .S1_ca ⟨14, by decide⟩))) :=
      a8_base_cb31_lo32 v hv
    rw [Bool.xor_assoc (v (wire .S1_out ⟨32, by decide⟩))
      (v (wire .S2_hi ⟨43, by decide⟩)) (v (wire .S1_ca ⟨14, by decide⟩))]
    rw [← hbase]
    cases v (wire .S1_cb ⟨31, by decide⟩) <;> cases v' (wire .S1_cb ⟨31, by decide⟩) <;>
      cases v (wire .S1_is ⟨15, by decide⟩) <;> cases v' (wire .S1_is ⟨15, by decide⟩) <;>
      cases v (wire .S1_lo ⟨32, by decide⟩) <;> cases v' (wire .S1_lo ⟨32, by decide⟩) <;> rfl

  have hxy_of_C : Cexpr = false →
      ((v (wire .S1_cb ⟨30, by decide⟩) ^^ v (wire .S1_is ⟨14, by decide⟩)) = Qexpr) := by
    intro hC
    have h29eq : v (wire .S1_cb ⟨29, by decide⟩) = v (wire .S1_is ⟨13, by decide⟩) := by
      have h := hCbase
      rw [hC] at h
      exact a8_bool_eq_of_xor_eq_false' h
    have hg38 := hv _ a8_gate38_mem
    simp only [GateOp.eval, maj3] at hg38
    have h30eq : v (wire .S1_cb ⟨30, by decide⟩) = v (wire .S1_is ⟨13, by decide⟩) := by
      rw [hg38, ← h29eq]
      cases v (wire .S1_cb ⟨29, by decide⟩) <;> cases v (wire .S1_lo ⟨30, by decide⟩) <;> rfl
    have hb : v (wire .S1_is ⟨13, by decide⟩) =
        (v (wire .S1_ca ⟨12, by decide⟩) ^^ v (wire .S2_hi ⟨41, by decide⟩)) :=
      a8_base_is13 v hv
    have hp24 := hp _ a8_pin24_mem
    have hp31 := hp _ a8_pin31_mem
    have hp16 := hp _ a8_pin16_mem
    simp only at hp24 hp31 hp16
    have hp24' : v (wire .S1_ca ⟨12, by decide⟩) = g.getLsbD 24 := hp24
    have hp31' : v (wire .S1_is ⟨14, by decide⟩) = g.getLsbD 31 := hp31
    have hp16' : v (wire .S2_hi ⟨41, by decide⟩) = g.getLsbD 16 := hp16
    rw [h30eq, hb, hp24', hp31', hp16']
    simp only [Qexpr, bitParity, Bool.xor_false]
    cases g.getLsbD 24 <;> cases g.getLsbD 31 <;> cases g.getLsbD 16 <;> rfl
  have hLo33' : d (wire .S1_lo ⟨33, by decide⟩) =
      (Cexpr ^^ (d (wire .S1_cb ⟨31, by decide⟩) &&
        (v (wire .S1_out ⟨32, by decide⟩) ^^ v (wire .S1_ca ⟨14, by decide⟩)))) := by
    have h15 : (v (wire .S1_hi ⟨15, by decide⟩) ^^ v (wire .S1_lo ⟨15, by decide⟩)) =
        v (wire .S2_hi ⟨43, by decide⟩) := by
      rw [Bool.xor_comm]
      exact a8_base_lo15_hi15 v hv
    rw [hLo33, hca15, hcb32, h15]
    cases hC : Cexpr <;> cases d (wire .S1_cb ⟨31, by decide⟩) <;>
      cases v (wire .S1_hi ⟨15, by decide⟩) <;>
      cases v (wire .S1_out ⟨32, by decide⟩) <;>
      cases v (wire .S2_hi ⟨43, by decide⟩) <;>
      cases v (wire .S1_ca ⟨14, by decide⟩) <;> rfl
  have hcovHi :
      ((wireWord (evalCircuit o (g ^^^ atom 8)) .S1_hi).getLsbD 32 =
        (wireWord (evalCircuit o g) .S1_hi).getLsbD 32) ↔
        d (wire .S1_hi ⟨32, by decide⟩) = false := by
    have h1 := wireWord_getLsbD (evalCircuit o (g ^^^ atom 8)) .S1_hi ⟨32, by decide⟩
    have h2 := wireWord_getLsbD (evalCircuit o g) .S1_hi ⟨32, by decide⟩
    rw [h1, h2]
    change (v' (wire .S1_hi ⟨32, by decide⟩) = v (wire .S1_hi ⟨32, by decide⟩)) ↔
      d (wire .S1_hi ⟨32, by decide⟩) = false
    unfold d diffVal
    cases v (wire .S1_hi ⟨32, by decide⟩) <;> cases v' (wire .S1_hi ⟨32, by decide⟩) <;> simp
  have hcovLo :
      ((wireWord (evalCircuit o (g ^^^ atom 8)) .S1_lo).getLsbD 33 =
        (wireWord (evalCircuit o g) .S1_lo).getLsbD 33) ↔
        d (wire .S1_lo ⟨33, by decide⟩) = false := by
    have h1 := wireWord_getLsbD (evalCircuit o (g ^^^ atom 8)) .S1_lo ⟨33, by decide⟩
    have h2 := wireWord_getLsbD (evalCircuit o g) .S1_lo ⟨33, by decide⟩
    rw [h1, h2]
    change (v' (wire .S1_lo ⟨33, by decide⟩) = v (wire .S1_lo ⟨33, by decide⟩)) ↔
      d (wire .S1_lo ⟨33, by decide⟩) = false
    unfold d diffVal
    cases v (wire .S1_lo ⟨33, by decide⟩) <;> cases v' (wire .S1_lo ⟨33, by decide⟩) <;> simp
  apply Bool.eq_iff_iff.mpr
  rw [G8_iff_cover, hcovHi, hcovLo, hHi32, hLo33']
  by_cases hC : Cexpr = false
  · have hxy := hxy_of_C hC
    have ht : d (wire .S1_cb ⟨31, by decide⟩) = (true ^^ Qexpr) := by
      have h := hdcb31
      rw [hC] at h
      simp only [Bool.and_false, Bool.xor_false] at h
      rw [h]
      rw [Bool.xor_assoc true (v (wire .S1_cb ⟨30, by decide⟩)) (v (wire .S1_is ⟨14, by decide⟩))]
      rw [hxy]
    rw [hC]
    rw [ht]
    cases Qexpr <;> simp
  · have hCt : Cexpr = true := by
      cases hv : Cexpr
      · exact absurd hv hC
      · rfl
    rw [hCt] at *
    cases ht : d (wire .S1_cb ⟨31, by decide⟩) <;> simp

theorem G8_exact_kernel_compat (o : Output) (g : W40) :
    G o g (8 : Fin 10) =
      ((!(typeOf o g).C) && ((GetBit (zOf g) 6) ^^ (typeOf o g).q0)) := by
  rw [G8_exact_kernel]
  have hz6 : GetBit (zOf g) 6 = q2Bit g := by
    unfold GetBit
    exact zOf_get6 g
  rw [hz6]
  simp [typeOf, q0Bit, cLinBit, q2Bit]

end XSinV.Opt.KActivityKernel
