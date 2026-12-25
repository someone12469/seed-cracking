import XSinV.Opt.KActivity.Base

/-!
# Kernel-only word-valuation reduction for the K activity obligations

This module isolates a purely kernel-checked reduction which was prepared while
attacking the nine `g<N>_words` obligations.

`vOfWordsA_eq_evalCircuit` says: a twelve-word valuation satisfying all 600 gate
equations, matching the forty guess pins, and whose `S1_out`/`S2_out` words equal
the output words, is **exactly** the executable `evalCircuit` valuation.  It is
proved by the generic simulation induction `runGates_agree` (no `bv_decide`,
no native axiom).

Consequently each word-level activity obligation is equivalent to the
corresponding pointwise statement about `evalCircuit o g` and
`evalCircuit o (g ^^^ atom i)`; the equivalence can be used by any future
structural or certificate proof without redoing the 600-gate bridge.
-/

namespace XSinV.Opt

open XSinV

theorem initialValuation_guessPin (o : Output) (g : W40) (p : GuessPin)
    (hp : p ∈ guessPins) :
    initialValuation o g p.wire = g.getLsbD p.bit.val := by
  unfold initialValuation
  rw [foldl_setWire_eq_of_mem guessPins g (outputSeed o) p hp guessWires_nodup_kernel]

theorem initialValuation_out1_bit (o : Output) (g : W40) (i : Fin 64) :
    initialValuation o g (.S1_out, i) = o.1.getLsbD i.val := by
  unfold initialValuation
  have hnot : ∀ p ∈ guessPins, p.wire ≠ (.S1_out, i) := by
    intro p hp hEq
    exact (guessPin_wire_not_out hp).1 (congrArg Prod.fst hEq)
  rw [foldl_setWire_not_mem guessPins g (outputSeed o) hnot]
  simp [outputSeed]

theorem initialValuation_out2_bit (o : Output) (g : W40) (i : Fin 64) :
    initialValuation o g (.S2_out, i) = o.2.getLsbD i.val := by
  unfold initialValuation
  have hnot : ∀ p ∈ guessPins, p.wire ≠ (.S2_out, i) := by
    intro p hp hEq
    exact (guessPin_wire_not_out hp).2 (congrArg Prod.fst hEq)
  rw [foldl_setWire_not_mem guessPins g (outputSeed o) hnot]
  simp [outputSeed]

theorem vOfWordsA_guessPin {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : W64}
    {g : W40} (hp : pinMatchA
      (vOfWordsA w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11) g = true)
    {p : GuessPin} (hpm : p ∈ guessPins) :
    vOfWordsA w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 p.wire =
      g.getLsbD p.bit.val := by
  have h := (List.all_eq_true.mp hp) p hpm
  simpa using h

theorem vOfWordsA_out1_bit (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : W64)
    (i : Fin 64) :
    vOfWordsA w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 (.S1_out, i) =
      w5.getLsbD i.val := by
  rfl

theorem vOfWordsA_out2_bit (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : W64)
    (i : Fin 64) :
    vOfWordsA w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 (.S2_out, i) =
      w11.getLsbD i.val := by
  rfl

/-- A satisfying word valuation with the right pins and output words is the
executable circuit valuation. -/
theorem vOfWordsA_eq_evalCircuit (o : Output) (g : W40)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : W64)
    (hgate : allGatesWordsA w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 = true)
    (hpin : pinMatchA
      (vOfWordsA w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11) g = true)
    (hout1 : w5 = o.1) (hout2 : w11 = o.2) :
    vOfWordsA w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 = evalCircuit o g := by
  let v : Valuation := vOfWordsA w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11
  have hsat : ∀ gate ∈ CutsetCircuit, v gate.lhs = gate.op.eval v := by
    intro gate hg
    have h := (List.all_eq_true.mp hgate) gate hg
    simpa [v] using h
  have hinit : ∀ x, externalInputB x = true → initialValuation o g x = v x := by
    intro x hx
    rcases x with ⟨grp, i⟩
    cases grp with
    | S1_out =>
        rw [initialValuation_out1_bit]
        have hv : v (WireGroup.S1_out, i) = w5.getLsbD i.val := rfl
        rw [hv, hout1]
    | S2_out =>
        rw [initialValuation_out2_bit]
        have hv : v (WireGroup.S2_out, i) = w11.getLsbD i.val := rfl
        rw [hv, hout2]
    | S1_lo | S1_hi | S1_ca | S1_is | S1_cb | S2_lo | S2_hi | S2_ca | S2_is | S2_cb =>
        have hx' := hx
        simp only [externalInputB] at hx'
        have hmem := memWire_eq_true.mp hx'
        rcases List.mem_map.mp hmem with ⟨p, hp, hpeq⟩
        rw [← hpeq, initialValuation_guessPin o g p hp]
        exact (vOfWordsA_guessPin (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3)
          (w4 := w4) (w5 := w5) (w6 := w6) (w7 := w7) (w8 := w8) (w9 := w9)
          (w10 := w10) (w11 := w11) hpin hp).symm
  have hrun := runGates_agree CutsetCircuit [] (initialValuation o g) v
    hinit (by simp) topoFrom_nil_CutsetCircuit hsat
  funext x
  rcases wire_covered x with he | hm
  · exact (hrun x (Or.inl he)).symm
  · exact (hrun x (Or.inr (Or.inr hm))).symm

/-- The same reduction without separate output hypotheses: the outputs are read
off from the base valuation's `S1_out` and `S2_out` words. -/
theorem vOfWordsA_eq_evalCircuit_of_out (o : Output) (g : W40)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : W64)
    (hgate : allGatesWordsA w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 = true)
    (hpin : pinMatchA
      (vOfWordsA w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11) g = true)
    (hout1 : w5 = o.1) (hout2 : w11 = o.2) :
    vOfWordsA w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 = evalCircuit o g :=
  vOfWordsA_eq_evalCircuit o g w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11
    hgate hpin hout1 hout2

/-- The two `S1_lo`/`S1_hi` words of a satisfying word valuation equal the
`wireWord`s of `evalCircuit`. -/
theorem word_eq_evalCircuit_lo (o : Output) (g : W40)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : W64)
    (hgate : allGatesWordsA w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 = true)
    (hpin : pinMatchA
      (vOfWordsA w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11) g = true)
    (hout1 : w5 = o.1) (hout2 : w11 = o.2) :
    w0 = wireWord (evalCircuit o g) .S1_lo := by
  have h := congrFun (vOfWordsA_eq_evalCircuit o g
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 hgate hpin hout1 hout2)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbit := h (.S1_lo, ⟨i, hi⟩)
  unfold wireWord
  rw [wordOfBits_getLsbD _ i hi]
  exact hbit

theorem word_eq_evalCircuit_hi (o : Output) (g : W40)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : W64)
    (hgate : allGatesWordsA w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 = true)
    (hpin : pinMatchA
      (vOfWordsA w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11) g = true)
    (hout1 : w5 = o.1) (hout2 : w11 = o.2) :
    w1 = wireWord (evalCircuit o g) .S1_hi := by
  have h := congrFun (vOfWordsA_eq_evalCircuit o g
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 hgate hpin hout1 hout2)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbit := h (.S1_hi, ⟨i, hi⟩)
  unfold wireWord
  rw [wordOfBits_getLsbD _ i hi]
  exact hbit

end XSinV.Opt
