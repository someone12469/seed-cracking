import XSinV.Opt.KActivityKernel.G1ExactAux
import XSinV.Opt.KActivityKernel.G1AssHolds
import XSinV.Opt.KActivityKernel.G1BranchCheck
import XSinV.Opt.KActivityKernel.Reduce

/-!
# Kernel-only proof of the atom-1 activity identity

The exact identity is

  `G o g 1 = !C && q1 && !(q2 xor q0)`.

Its reverse direction (`G1 => F1`) uses a compact difference certificate in
`G1RevData.lean` and majority-gate derivative identities.  The forward
direction (`F1 => G1`) uses the 15 affine branch certificates `g1Cert14..28`
in `G1BranchData.lean`, checked by the kernel validator of `G1BranchSem.lean`,
and the local ripple lemma of `G1ExactAux.lean`.
-/

namespace XSinV.Opt.KActivityKernel

open XSinV

set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000

/-- The atom-1 carry-advance value `T_j = ca[j] xor is[j+1]`, read through
the wire-word word interface (no Fin bound needed in statements). -/
def g1Tval (v : Valuation) (j : Nat) : Bool :=
  (wireWord v .S1_ca).getLsbD j ^^
    (wireWord v .S1_is).getLsbD (j + 1)

/-- The atom-1 activity value `I_j = ca[j] xor cb[j+17]`. -/
def g1Ival (v : Valuation) (j : Nat) : Bool :=
  (wireWord v .S1_ca).getLsbD j ^^
    (wireWord v .S1_cb).getLsbD (j + 17)

theorem g1Trow_of_val (v : Valuation) (j : Nat) (hj : j < 64) (hj1 : j + 1 < 64)
    (h : g1Tval v j = true) :
    wireParity v (bitOfWire (wire .S1_ca ⟨j, hj⟩) ^^^
      bitOfWire (wire .S1_is ⟨j + 1, hj1⟩)) = true := by
  unfold g1Tval at h
  rw [wireWord_getLsbD_nat v .S1_ca j hj,
    wireWord_getLsbD_nat v .S1_is (j + 1) hj1] at h
  simpa [wireParity_xor, wireParity_bitOfWire, wire] using h

theorem g1TKrow_of_val (v : Valuation) (j : Nat) (hj : j < 64) (hj1 : j + 1 < 64)
    (h : g1Tval v j = false) :
    wireParity v (bitOfWire (wire .S1_ca ⟨j, hj⟩) ^^^
      bitOfWire (wire .S1_is ⟨j + 1, hj1⟩)) = false := by
  unfold g1Tval at h
  rw [wireWord_getLsbD_nat v .S1_ca j hj,
    wireWord_getLsbD_nat v .S1_is (j + 1) hj1] at h
  simpa [wireParity_xor, wireParity_bitOfWire, wire] using h

theorem g1Irow_of_val (v : Valuation) (j : Nat) (hj : j < 64) (hj17 : j + 17 < 64)
    (h : g1Ival v j = true) :
    wireParity v (bitOfWire (wire .S1_ca ⟨j, hj⟩) ^^^
      bitOfWire (wire .S1_cb ⟨j + 17, hj17⟩)) = true := by
  unfold g1Ival at h
  rw [wireWord_getLsbD_nat v .S1_ca j hj,
    wireWord_getLsbD_nat v .S1_cb (j + 17) hj17] at h
  simpa [wireParity_xor, wireParity_bitOfWire, wire] using h


/-! ## Turning a passing branch certificate into `G o g 1 = true` -/

theorem g1_canonVal_eq_evalCircuit (o : Output) (g : W40) (c : BranchCert)
    (hok : branchOK c = true)
    (hext : g1ExternalOK c = true)
    (hass : ∀ j (hj : j < c.ass.length),
      wireParity (evalCircuit o g) c.ass[j].row = c.ass[j].cons) :
    canonVal (evalCircuit o g) c.delta = evalCircuit o (g ^^^ atom 1) := by
  let v := evalCircuit o g
  have hsat : ∀ g₀ ∈ CutsetCircuit,
      canonVal v c.delta g₀.lhs = g₀.op.eval (canonVal v c.delta) :=
    branchOK_canon_satisfies c v hok (evalCircuit_satisfies o g) hass
  have hinit : ∀ x, externalInputB x = true →
      initialValuation o (g ^^^ atom 1) x = canonVal v c.delta x := by
    intro x hx
    rcases x with ⟨grp, i⟩
    cases grp with
    | S1_out =>
        rw [initialValuation_out1_bit]
        have hvo : v (wire .S1_out i) = o.1.getLsbD i.val := by
          have h := wireWord_getLsbD (evalCircuit o g) .S1_out i
          rw [evalCircuit_out1 o g] at h
          exact h.symm
        have hz := (g1OutOK_of_external hext i).1
        change o.1.getLsbD i.val = (v (wire .S1_out i) ^^
          deltaAt c.delta (wire .S1_out i))
        rw [hvo, hz]
        simp
    | S2_out =>
        rw [initialValuation_out2_bit]
        have hvo : v (wire .S2_out i) = o.2.getLsbD i.val := by
          have h := wireWord_getLsbD (evalCircuit o g) .S2_out i
          rw [evalCircuit_out2 o g] at h
          exact h.symm
        have hz := (g1OutOK_of_external hext i).2
        change o.2.getLsbD i.val = (v (wire .S2_out i) ^^
          deltaAt c.delta (wire .S2_out i))
        rw [hvo, hz]
        simp
    | S1_lo | S1_hi | S1_ca | S1_is | S1_cb | S2_lo | S2_hi | S2_ca | S2_is | S2_cb =>
        have hx' := hx
        simp only [externalInputB] at hx'
        have hmem := memWire_eq_true.mp hx'
        rcases List.mem_map.mp hmem with ⟨p, hp, hpeq⟩
        rw [← hpeq, initialValuation_guessPin o (g ^^^ atom 1) p hp]
        rw [BitVec.getLsbD_xor]
        have hvpin : v p.wire = g.getLsbD p.bit.val := by
          simpa [v] using evalCircuit_guessPin o g p hp
        have hdpin : deltaAt c.delta p.wire = (atom 1).getLsbD p.bit.val :=
          g1PinOK_of_external hext hp
        change (g.getLsbD p.bit.val ^^ (atom 1).getLsbD p.bit.val) =
          (v p.wire ^^ deltaAt c.delta p.wire)
        rw [hvpin, hdpin]
  have hrun := runGates_agree CutsetCircuit [] (initialValuation o (g ^^^ atom 1))
    (canonVal v c.delta) hinit (by simp) topoFrom_nil_CutsetCircuit hsat
  funext x
  rcases wire_covered x with hx | hx
  · exact (hrun x (Or.inl hx)).symm
  · exact (hrun x (Or.inr (Or.inr hx))).symm

theorem g1_G_of_branch (o : Output) (g : W40) (c : BranchCert)
    (hok : branchOK c = true)
    (hext : g1ExternalOK c = true)
    (hass : ∀ j (hj : j < c.ass.length),
      wireParity (evalCircuit o g) c.ass[j].row = c.ass[j].cons) :
    G o g (1 : Fin 10) = true := by
  let v := evalCircuit o g
  have hval : canonVal v c.delta = evalCircuit o (g ^^^ atom 1) :=
    g1_canonVal_eq_evalCircuit o g c hok hext hass
  have hloeq : wireWord (evalCircuit o (g ^^^ atom 1)) .S1_lo = wireWord v .S1_lo := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [wireWord_getLsbD_nat (evalCircuit o (g ^^^ atom 1)) .S1_lo i hi,
      wireWord_getLsbD_nat v .S1_lo i hi]
    have hb := congrFun hval (wire .S1_lo ⟨i, hi⟩)
    have hz := (g1StateOK_of_external hext ⟨i, hi⟩).1
    change evalCircuit o (g ^^^ atom 1) (wire .S1_lo ⟨i, hi⟩) =
      v (wire .S1_lo ⟨i, hi⟩)
    rw [← hb]
    simp [canonVal, hz]
  have hhieq : wireWord (evalCircuit o (g ^^^ atom 1)) .S1_hi = wireWord v .S1_hi := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [wireWord_getLsbD_nat (evalCircuit o (g ^^^ atom 1)) .S1_hi i hi,
      wireWord_getLsbD_nat v .S1_hi i hi]
    have hb := congrFun hval (wire .S1_hi ⟨i, hi⟩)
    have hz := (g1StateOK_of_external hext ⟨i, hi⟩).2
    change evalCircuit o (g ^^^ atom 1) (wire .S1_hi ⟨i, hi⟩) =
      v (wire .S1_hi ⟨i, hi⟩)
    rw [← hb]
    simp [canonVal, hz]
  have hrec : recovered o (g ^^^ atom 1) = recovered o g := by
    dsimp only [recovered]
    rw [hloeq, hhieq]
  exact (recovered_xor_atom_eq_iff_G o g (1 : Fin 10)).mp hrec

/-! ## Forward direction: `F1 => G1` via the affine branch certificates -/

theorem g1_branch_good (o : Output) (g : W40) (K : Nat)
    (hK14 : 14 ≤ K) (hK28 : K ≤ 28)
    (hTlt : ∀ j, 14 ≤ j → j < K → g1Tval (evalCircuit o g) j = true)
    (hTK : K < 28 → g1Tval (evalCircuit o g) K = false)
    (hF1 : ((!(typeOf o g).C) && q1Bit g &&
      (!(q2Bit g ^^ (typeOf o g).q0))) = true) :
    G o g (1 : Fin 10) = true := by
  let v := evalCircuit o g
  let v' := evalCircuit o (g ^^^ atom 1)
  let d := diffVal v v'
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v :=
    evalCircuit_satisfies o g
  have hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val :=
    pin_values_of_pinMatch o g
  have hF1' := hF1
  simp only [Bool.and_eq_true] at hF1'
  obtain ⟨⟨hCfalse, hq1true⟩, hq02false⟩ := hF1'
  have hCfalse' : (typeOf o g).C = false := by simpa using hCfalse
  have hq02false' : (q2Bit g ^^ (typeOf o g).q0) = false := by
    simpa using hq02false
  have hq1w : (v (wire .S1_ca 14) ^^ v (wire .S1_is 14)) = true := by
    have h := hq1true
    rw [g1_q1_wire o g] at h
    exact h
  have hq02w : (v (wire .S1_ca 12) ^^ v (wire .S1_is 14) ^^
      v (wire .S2_hi 41)) = false := by
    have h := hq02false'
    change (q2Bit g ^^ q0Bit g) = false at h
    rw [g1_q2_wire o g, g1_q0_wire o g] at h
    simpa [Bool.xor_assoc] using h
  have hout30 : v (wire .S1_out 30) = o.1.getLsbD 30 := by
    have h := wireWord_getLsbD (evalCircuit o g) .S1_out 30
    rw [evalCircuit_out1 o g] at h
    exact h.symm
  have hCbase := baseline_C v g o hv hp hout30
  have hCw : (v (wire .S1_cb 29) ^^ v (wire .S1_is 13)) = false := by
    have h := hCfalse'
    change (bitParity g [11, 15] ^^ o.1.getLsbD 30) = false at h
    rw [← hCbase] at h
    exact h
  have hcb29eq : v (wire .S1_cb 29) = v (wire .S1_is 13) :=
    g1_bool_eq_of_xor_false hCw
  have hgate13 : v (wire .S1_is 13) =
      (v (wire .S2_hi 41) ^^ v (wire .S1_ca 12)) := by
    simpa [GateOp.eval] using hv _ g1_gate_is13_mem
  have his13_eq_is14 : v (wire .S1_is 13) = v (wire .S1_is 14) := by
    apply g1_bool_eq_of_xor_false
    rw [hgate13]
    have h := hq02w
    simpa [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm] using h
  have hw30 : v (wire .S1_cb 30) =
      maj3 (v (wire .S1_cb 29)) (v (wire .S1_is 13)) (v (wire .S1_lo 30)) := by
    simpa [GateOp.eval] using hv _ g1_gate_cb30_mem
  have hcb30_eq_cb29 : v (wire .S1_cb 30) = v (wire .S1_cb 29) := by
    rw [hw30, ← hcb29eq]
    cases hA : v (wire .S1_cb 29) <;> cases hB : v (wire .S1_lo 30) <;>
      simp [maj3]
  have hcb30_eq_is14 : v (wire .S1_cb 30) = v (wire .S1_is 14) := by
    rw [hw30, ← hcb29eq, ← his13_eq_is14, hcb29eq]
    cases hA : v (wire .S1_is 13) <;> cases hB : v (wire .S1_lo 30) <;>
      simp [maj3]
  have hw31 : v (wire .S1_cb 31) =
      maj3 (v (wire .S1_cb 30)) (v (wire .S1_is 14)) (v (wire .S1_lo 31)) := by
    simpa [GateOp.eval] using hv _ g1_gate_cb31_mem
  have hcb31_eq_is14 : v (wire .S1_cb 31) = v (wire .S1_is 14) := by
    rw [hw31, ← hcb30_eq_is14]
    cases hA : v (wire .S1_cb 30) <;> cases hB : v (wire .S1_lo 31) <;>
      simp [maj3]
  have hI14 : (v (wire .S1_ca 14) ^^ v (wire .S1_cb 31)) = true := by
    rw [hcb31_eq_is14]
    exact hq1w
  have hIval : ∀ n, 14 + n ≤ K → g1Ival v (14 + n) = true := by
    intro n
    induction n with
    | zero =>
        intro _
        dsimp only [g1Ival]
        rw [wireWord_getLsbD_nat v .S1_ca 14 (by decide),
          wireWord_getLsbD_nat v .S1_cb (14 + 17) (by decide)]
        change (v (wire .S1_ca 14) ^^ v (wire .S1_cb 31)) = true
        exact hI14
    | succ n ih =>
        intro hn
        have hlt : 14 + n < K := by omega
        have hprev : g1Ival v (14 + n) = true := ih (by omega)
        have hIwire : (v (wire .S1_ca ⟨14 + n, by omega⟩) ^^
            v (wire .S1_cb ⟨14 + n + 17, by omega⟩)) = true := by
          dsimp only [g1Ival] at hprev
          rw [wireWord_getLsbD_nat v .S1_ca (14 + n) (by omega),
            wireWord_getLsbD_nat v .S1_cb (14 + n + 17) (by omega)] at hprev
          exact hprev
        have hTval := hTlt (14 + n) (by omega) hlt
        change g1Tval v (14 + n) = true at hTval
        have hTwire : (v (wire .S1_ca ⟨14 + n, by omega⟩) ^^
            v (wire .S1_is ⟨14 + n + 1, by omega⟩)) = true := by
          unfold g1Tval at hTval
          rw [wireWord_getLsbD_nat v .S1_ca (14 + n) (by omega),
            wireWord_getLsbD_nat v .S1_is (14 + n + 1) (by omega)] at hTval
          exact hTval
        have hlin := g1Tlin v hv (14 + n) (by omega) (by omega)
        have hnext := g1_ripple_step v hv (14 + n) (by omega) (by omega)
          hIwire hTwire hlin
        dsimp only [g1Ival]
        rw [show 14 + (n + 1) = 14 + n + 1 by omega]
        rw [wireWord_getLsbD_nat v .S1_ca (14 + n + 1) (by omega),
          wireWord_getLsbD_nat v .S1_cb (14 + n + 1 + 17) (by omega)]
        change (v (wire .S1_ca ⟨14 + n + 1, by omega⟩) ^^
          v (wire .S1_cb ⟨14 + n + 18, by omega⟩)) = true
        exact hnext
  have hIall : ∀ j, 14 ≤ j → j ≤ K → g1Ival v j = true := by
    intro j hj14 hjK
    have hjsub : j = 14 + (j - 14) := by omega
    rw [hjsub]
    exact hIval (j - 14) (by omega)
  have hrow_q1 : wireParity v
      ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 14))) = true := by
    simpa [wireParity_xor, wireParity_bitOfWire, wire] using hq1w
  have hrow_q02 : wireParity v
      ((bitOfWire (wire .S1_ca 12)) ^^^ (bitOfWire (wire .S1_is 14)) ^^^
        (bitOfWire (wire .S2_hi 41))) = false := by
    simpa [wireParity_xor, wireParity_bitOfWire, wire] using hq02w
  have hrow_C : wireParity v
      ((bitOfWire (wire .S1_is 13)) ^^^ (bitOfWire (wire .S1_cb 29))) = false := by
    simpa [wireParity_xor, wireParity_bitOfWire, Bool.xor_comm] using hCw
  have hcb30xor : (v (wire .S1_cb 29) ^^ v (wire .S1_cb 30)) = false := by
    rw [hcb30_eq_cb29]
    simp
  have hrow_cb30 : wireParity v
      ((bitOfWire (wire .S1_cb 29)) ^^^ (bitOfWire (wire .S1_cb 30))) = false := by
    simpa [wireParity_xor, wireParity_bitOfWire, wire] using hcb30xor
  have hcb31xor : (v (wire .S1_cb 30) ^^ v (wire .S1_cb 31)) = false := by
    rw [hcb31_eq_is14, hcb30_eq_is14]
    simp
  have hrow_cb31 : wireParity v
      ((bitOfWire (wire .S1_cb 30)) ^^^ (bitOfWire (wire .S1_cb 31))) = false := by
    simpa [wireParity_xor, wireParity_bitOfWire, wire] using hcb31xor
  have hIrow := hIall
  have hTrow := hTlt
  have hTKrow := hTK
  have hKcases : K = 14 ∨ K = 15 ∨ K = 16 ∨ K = 17 ∨ K = 18 ∨ K = 19 ∨
      K = 20 ∨ K = 21 ∨ K = 22 ∨ K = 23 ∨ K = 24 ∨ K = 25 ∨ K = 26 ∨
      K = 27 ∨ K = 28 := by omega
  rcases hKcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1_G_of_branch o g g1Cert14 g1Cert14_branchOK g1Cert14_externalOK
      (g1Cert14_ass_holds v
        hrow_q1
        hrow_q02
        hrow_C
        hrow_cb30
        hrow_cb31
        (g1Irow_of_val v 14 (by omega) (by omega) (hIrow 14 (by omega) (by omega)))
        (g1TKrow_of_val v 14 (by omega) (by omega) (hTKrow (by omega)))
      )
  · exact g1_G_of_branch o g g1Cert15 g1Cert15_branchOK g1Cert15_externalOK
      (g1Cert15_ass_holds v
        hrow_q1
        hrow_q02
        hrow_C
        hrow_cb30
        hrow_cb31
        (g1Irow_of_val v 14 (by omega) (by omega) (hIrow 14 (by omega) (by omega)))
        (g1Irow_of_val v 15 (by omega) (by omega) (hIrow 15 (by omega) (by omega)))
        (g1Trow_of_val v 14 (by omega) (by omega) (hTrow 14 (by omega) (by omega)))
        (g1TKrow_of_val v 15 (by omega) (by omega) (hTKrow (by omega)))
      )
  · exact g1_G_of_branch o g g1Cert16 g1Cert16_branchOK g1Cert16_externalOK
      (g1Cert16_ass_holds v
        hrow_q1
        hrow_q02
        hrow_C
        hrow_cb30
        hrow_cb31
        (g1Irow_of_val v 14 (by omega) (by omega) (hIrow 14 (by omega) (by omega)))
        (g1Irow_of_val v 15 (by omega) (by omega) (hIrow 15 (by omega) (by omega)))
        (g1Irow_of_val v 16 (by omega) (by omega) (hIrow 16 (by omega) (by omega)))
        (g1Trow_of_val v 14 (by omega) (by omega) (hTrow 14 (by omega) (by omega)))
        (g1Trow_of_val v 15 (by omega) (by omega) (hTrow 15 (by omega) (by omega)))
        (g1TKrow_of_val v 16 (by omega) (by omega) (hTKrow (by omega)))
      )
  · exact g1_G_of_branch o g g1Cert17 g1Cert17_branchOK g1Cert17_externalOK
      (g1Cert17_ass_holds v
        hrow_q1
        hrow_q02
        hrow_C
        hrow_cb30
        hrow_cb31
        (g1Irow_of_val v 14 (by omega) (by omega) (hIrow 14 (by omega) (by omega)))
        (g1Irow_of_val v 15 (by omega) (by omega) (hIrow 15 (by omega) (by omega)))
        (g1Irow_of_val v 16 (by omega) (by omega) (hIrow 16 (by omega) (by omega)))
        (g1Irow_of_val v 17 (by omega) (by omega) (hIrow 17 (by omega) (by omega)))
        (g1Trow_of_val v 14 (by omega) (by omega) (hTrow 14 (by omega) (by omega)))
        (g1Trow_of_val v 15 (by omega) (by omega) (hTrow 15 (by omega) (by omega)))
        (g1Trow_of_val v 16 (by omega) (by omega) (hTrow 16 (by omega) (by omega)))
        (g1TKrow_of_val v 17 (by omega) (by omega) (hTKrow (by omega)))
      )
  · exact g1_G_of_branch o g g1Cert18 g1Cert18_branchOK g1Cert18_externalOK
      (g1Cert18_ass_holds v
        hrow_q1
        hrow_q02
        hrow_C
        hrow_cb30
        hrow_cb31
        (g1Irow_of_val v 14 (by omega) (by omega) (hIrow 14 (by omega) (by omega)))
        (g1Irow_of_val v 15 (by omega) (by omega) (hIrow 15 (by omega) (by omega)))
        (g1Irow_of_val v 16 (by omega) (by omega) (hIrow 16 (by omega) (by omega)))
        (g1Irow_of_val v 17 (by omega) (by omega) (hIrow 17 (by omega) (by omega)))
        (g1Irow_of_val v 18 (by omega) (by omega) (hIrow 18 (by omega) (by omega)))
        (g1Trow_of_val v 14 (by omega) (by omega) (hTrow 14 (by omega) (by omega)))
        (g1Trow_of_val v 15 (by omega) (by omega) (hTrow 15 (by omega) (by omega)))
        (g1Trow_of_val v 16 (by omega) (by omega) (hTrow 16 (by omega) (by omega)))
        (g1Trow_of_val v 17 (by omega) (by omega) (hTrow 17 (by omega) (by omega)))
        (g1TKrow_of_val v 18 (by omega) (by omega) (hTKrow (by omega)))
      )
  · exact g1_G_of_branch o g g1Cert19 g1Cert19_branchOK g1Cert19_externalOK
      (g1Cert19_ass_holds v
        hrow_q1
        hrow_q02
        hrow_C
        hrow_cb30
        hrow_cb31
        (g1Irow_of_val v 14 (by omega) (by omega) (hIrow 14 (by omega) (by omega)))
        (g1Irow_of_val v 15 (by omega) (by omega) (hIrow 15 (by omega) (by omega)))
        (g1Irow_of_val v 16 (by omega) (by omega) (hIrow 16 (by omega) (by omega)))
        (g1Irow_of_val v 17 (by omega) (by omega) (hIrow 17 (by omega) (by omega)))
        (g1Irow_of_val v 18 (by omega) (by omega) (hIrow 18 (by omega) (by omega)))
        (g1Irow_of_val v 19 (by omega) (by omega) (hIrow 19 (by omega) (by omega)))
        (g1Trow_of_val v 14 (by omega) (by omega) (hTrow 14 (by omega) (by omega)))
        (g1Trow_of_val v 15 (by omega) (by omega) (hTrow 15 (by omega) (by omega)))
        (g1Trow_of_val v 16 (by omega) (by omega) (hTrow 16 (by omega) (by omega)))
        (g1Trow_of_val v 17 (by omega) (by omega) (hTrow 17 (by omega) (by omega)))
        (g1Trow_of_val v 18 (by omega) (by omega) (hTrow 18 (by omega) (by omega)))
        (g1TKrow_of_val v 19 (by omega) (by omega) (hTKrow (by omega)))
      )
  · exact g1_G_of_branch o g g1Cert20 g1Cert20_branchOK g1Cert20_externalOK
      (g1Cert20_ass_holds v
        hrow_q1
        hrow_q02
        hrow_C
        hrow_cb30
        hrow_cb31
        (g1Irow_of_val v 14 (by omega) (by omega) (hIrow 14 (by omega) (by omega)))
        (g1Irow_of_val v 15 (by omega) (by omega) (hIrow 15 (by omega) (by omega)))
        (g1Irow_of_val v 16 (by omega) (by omega) (hIrow 16 (by omega) (by omega)))
        (g1Irow_of_val v 17 (by omega) (by omega) (hIrow 17 (by omega) (by omega)))
        (g1Irow_of_val v 18 (by omega) (by omega) (hIrow 18 (by omega) (by omega)))
        (g1Irow_of_val v 19 (by omega) (by omega) (hIrow 19 (by omega) (by omega)))
        (g1Irow_of_val v 20 (by omega) (by omega) (hIrow 20 (by omega) (by omega)))
        (g1Trow_of_val v 14 (by omega) (by omega) (hTrow 14 (by omega) (by omega)))
        (g1Trow_of_val v 15 (by omega) (by omega) (hTrow 15 (by omega) (by omega)))
        (g1Trow_of_val v 16 (by omega) (by omega) (hTrow 16 (by omega) (by omega)))
        (g1Trow_of_val v 17 (by omega) (by omega) (hTrow 17 (by omega) (by omega)))
        (g1Trow_of_val v 18 (by omega) (by omega) (hTrow 18 (by omega) (by omega)))
        (g1Trow_of_val v 19 (by omega) (by omega) (hTrow 19 (by omega) (by omega)))
        (g1TKrow_of_val v 20 (by omega) (by omega) (hTKrow (by omega)))
      )
  · exact g1_G_of_branch o g g1Cert21 g1Cert21_branchOK g1Cert21_externalOK
      (g1Cert21_ass_holds v
        hrow_q1
        hrow_q02
        hrow_C
        hrow_cb30
        hrow_cb31
        (g1Irow_of_val v 14 (by omega) (by omega) (hIrow 14 (by omega) (by omega)))
        (g1Irow_of_val v 15 (by omega) (by omega) (hIrow 15 (by omega) (by omega)))
        (g1Irow_of_val v 16 (by omega) (by omega) (hIrow 16 (by omega) (by omega)))
        (g1Irow_of_val v 17 (by omega) (by omega) (hIrow 17 (by omega) (by omega)))
        (g1Irow_of_val v 18 (by omega) (by omega) (hIrow 18 (by omega) (by omega)))
        (g1Irow_of_val v 19 (by omega) (by omega) (hIrow 19 (by omega) (by omega)))
        (g1Irow_of_val v 20 (by omega) (by omega) (hIrow 20 (by omega) (by omega)))
        (g1Irow_of_val v 21 (by omega) (by omega) (hIrow 21 (by omega) (by omega)))
        (g1Trow_of_val v 14 (by omega) (by omega) (hTrow 14 (by omega) (by omega)))
        (g1Trow_of_val v 15 (by omega) (by omega) (hTrow 15 (by omega) (by omega)))
        (g1Trow_of_val v 16 (by omega) (by omega) (hTrow 16 (by omega) (by omega)))
        (g1Trow_of_val v 17 (by omega) (by omega) (hTrow 17 (by omega) (by omega)))
        (g1Trow_of_val v 18 (by omega) (by omega) (hTrow 18 (by omega) (by omega)))
        (g1Trow_of_val v 19 (by omega) (by omega) (hTrow 19 (by omega) (by omega)))
        (g1Trow_of_val v 20 (by omega) (by omega) (hTrow 20 (by omega) (by omega)))
        (g1TKrow_of_val v 21 (by omega) (by omega) (hTKrow (by omega)))
      )
  · exact g1_G_of_branch o g g1Cert22 g1Cert22_branchOK g1Cert22_externalOK
      (g1Cert22_ass_holds v
        hrow_q1
        hrow_q02
        hrow_C
        hrow_cb30
        hrow_cb31
        (g1Irow_of_val v 14 (by omega) (by omega) (hIrow 14 (by omega) (by omega)))
        (g1Irow_of_val v 15 (by omega) (by omega) (hIrow 15 (by omega) (by omega)))
        (g1Irow_of_val v 16 (by omega) (by omega) (hIrow 16 (by omega) (by omega)))
        (g1Irow_of_val v 17 (by omega) (by omega) (hIrow 17 (by omega) (by omega)))
        (g1Irow_of_val v 18 (by omega) (by omega) (hIrow 18 (by omega) (by omega)))
        (g1Irow_of_val v 19 (by omega) (by omega) (hIrow 19 (by omega) (by omega)))
        (g1Irow_of_val v 20 (by omega) (by omega) (hIrow 20 (by omega) (by omega)))
        (g1Irow_of_val v 21 (by omega) (by omega) (hIrow 21 (by omega) (by omega)))
        (g1Irow_of_val v 22 (by omega) (by omega) (hIrow 22 (by omega) (by omega)))
        (g1Trow_of_val v 14 (by omega) (by omega) (hTrow 14 (by omega) (by omega)))
        (g1Trow_of_val v 15 (by omega) (by omega) (hTrow 15 (by omega) (by omega)))
        (g1Trow_of_val v 16 (by omega) (by omega) (hTrow 16 (by omega) (by omega)))
        (g1Trow_of_val v 17 (by omega) (by omega) (hTrow 17 (by omega) (by omega)))
        (g1Trow_of_val v 18 (by omega) (by omega) (hTrow 18 (by omega) (by omega)))
        (g1Trow_of_val v 19 (by omega) (by omega) (hTrow 19 (by omega) (by omega)))
        (g1Trow_of_val v 20 (by omega) (by omega) (hTrow 20 (by omega) (by omega)))
        (g1Trow_of_val v 21 (by omega) (by omega) (hTrow 21 (by omega) (by omega)))
        (g1TKrow_of_val v 22 (by omega) (by omega) (hTKrow (by omega)))
      )
  · exact g1_G_of_branch o g g1Cert23 g1Cert23_branchOK g1Cert23_externalOK
      (g1Cert23_ass_holds v
        hrow_q1
        hrow_q02
        hrow_C
        hrow_cb30
        hrow_cb31
        (g1Irow_of_val v 14 (by omega) (by omega) (hIrow 14 (by omega) (by omega)))
        (g1Irow_of_val v 15 (by omega) (by omega) (hIrow 15 (by omega) (by omega)))
        (g1Irow_of_val v 16 (by omega) (by omega) (hIrow 16 (by omega) (by omega)))
        (g1Irow_of_val v 17 (by omega) (by omega) (hIrow 17 (by omega) (by omega)))
        (g1Irow_of_val v 18 (by omega) (by omega) (hIrow 18 (by omega) (by omega)))
        (g1Irow_of_val v 19 (by omega) (by omega) (hIrow 19 (by omega) (by omega)))
        (g1Irow_of_val v 20 (by omega) (by omega) (hIrow 20 (by omega) (by omega)))
        (g1Irow_of_val v 21 (by omega) (by omega) (hIrow 21 (by omega) (by omega)))
        (g1Irow_of_val v 22 (by omega) (by omega) (hIrow 22 (by omega) (by omega)))
        (g1Irow_of_val v 23 (by omega) (by omega) (hIrow 23 (by omega) (by omega)))
        (g1Trow_of_val v 14 (by omega) (by omega) (hTrow 14 (by omega) (by omega)))
        (g1Trow_of_val v 15 (by omega) (by omega) (hTrow 15 (by omega) (by omega)))
        (g1Trow_of_val v 16 (by omega) (by omega) (hTrow 16 (by omega) (by omega)))
        (g1Trow_of_val v 17 (by omega) (by omega) (hTrow 17 (by omega) (by omega)))
        (g1Trow_of_val v 18 (by omega) (by omega) (hTrow 18 (by omega) (by omega)))
        (g1Trow_of_val v 19 (by omega) (by omega) (hTrow 19 (by omega) (by omega)))
        (g1Trow_of_val v 20 (by omega) (by omega) (hTrow 20 (by omega) (by omega)))
        (g1Trow_of_val v 21 (by omega) (by omega) (hTrow 21 (by omega) (by omega)))
        (g1Trow_of_val v 22 (by omega) (by omega) (hTrow 22 (by omega) (by omega)))
        (g1TKrow_of_val v 23 (by omega) (by omega) (hTKrow (by omega)))
      )
  · exact g1_G_of_branch o g g1Cert24 g1Cert24_branchOK g1Cert24_externalOK
      (g1Cert24_ass_holds v
        hrow_q1
        hrow_q02
        hrow_C
        hrow_cb30
        hrow_cb31
        (g1Irow_of_val v 14 (by omega) (by omega) (hIrow 14 (by omega) (by omega)))
        (g1Irow_of_val v 15 (by omega) (by omega) (hIrow 15 (by omega) (by omega)))
        (g1Irow_of_val v 16 (by omega) (by omega) (hIrow 16 (by omega) (by omega)))
        (g1Irow_of_val v 17 (by omega) (by omega) (hIrow 17 (by omega) (by omega)))
        (g1Irow_of_val v 18 (by omega) (by omega) (hIrow 18 (by omega) (by omega)))
        (g1Irow_of_val v 19 (by omega) (by omega) (hIrow 19 (by omega) (by omega)))
        (g1Irow_of_val v 20 (by omega) (by omega) (hIrow 20 (by omega) (by omega)))
        (g1Irow_of_val v 21 (by omega) (by omega) (hIrow 21 (by omega) (by omega)))
        (g1Irow_of_val v 22 (by omega) (by omega) (hIrow 22 (by omega) (by omega)))
        (g1Irow_of_val v 23 (by omega) (by omega) (hIrow 23 (by omega) (by omega)))
        (g1Irow_of_val v 24 (by omega) (by omega) (hIrow 24 (by omega) (by omega)))
        (g1Trow_of_val v 14 (by omega) (by omega) (hTrow 14 (by omega) (by omega)))
        (g1Trow_of_val v 15 (by omega) (by omega) (hTrow 15 (by omega) (by omega)))
        (g1Trow_of_val v 16 (by omega) (by omega) (hTrow 16 (by omega) (by omega)))
        (g1Trow_of_val v 17 (by omega) (by omega) (hTrow 17 (by omega) (by omega)))
        (g1Trow_of_val v 18 (by omega) (by omega) (hTrow 18 (by omega) (by omega)))
        (g1Trow_of_val v 19 (by omega) (by omega) (hTrow 19 (by omega) (by omega)))
        (g1Trow_of_val v 20 (by omega) (by omega) (hTrow 20 (by omega) (by omega)))
        (g1Trow_of_val v 21 (by omega) (by omega) (hTrow 21 (by omega) (by omega)))
        (g1Trow_of_val v 22 (by omega) (by omega) (hTrow 22 (by omega) (by omega)))
        (g1Trow_of_val v 23 (by omega) (by omega) (hTrow 23 (by omega) (by omega)))
        (g1TKrow_of_val v 24 (by omega) (by omega) (hTKrow (by omega)))
      )
  · exact g1_G_of_branch o g g1Cert25 g1Cert25_branchOK g1Cert25_externalOK
      (g1Cert25_ass_holds v
        hrow_q1
        hrow_q02
        hrow_C
        hrow_cb30
        hrow_cb31
        (g1Irow_of_val v 14 (by omega) (by omega) (hIrow 14 (by omega) (by omega)))
        (g1Irow_of_val v 15 (by omega) (by omega) (hIrow 15 (by omega) (by omega)))
        (g1Irow_of_val v 16 (by omega) (by omega) (hIrow 16 (by omega) (by omega)))
        (g1Irow_of_val v 17 (by omega) (by omega) (hIrow 17 (by omega) (by omega)))
        (g1Irow_of_val v 18 (by omega) (by omega) (hIrow 18 (by omega) (by omega)))
        (g1Irow_of_val v 19 (by omega) (by omega) (hIrow 19 (by omega) (by omega)))
        (g1Irow_of_val v 20 (by omega) (by omega) (hIrow 20 (by omega) (by omega)))
        (g1Irow_of_val v 21 (by omega) (by omega) (hIrow 21 (by omega) (by omega)))
        (g1Irow_of_val v 22 (by omega) (by omega) (hIrow 22 (by omega) (by omega)))
        (g1Irow_of_val v 23 (by omega) (by omega) (hIrow 23 (by omega) (by omega)))
        (g1Irow_of_val v 24 (by omega) (by omega) (hIrow 24 (by omega) (by omega)))
        (g1Irow_of_val v 25 (by omega) (by omega) (hIrow 25 (by omega) (by omega)))
        (g1Trow_of_val v 14 (by omega) (by omega) (hTrow 14 (by omega) (by omega)))
        (g1Trow_of_val v 15 (by omega) (by omega) (hTrow 15 (by omega) (by omega)))
        (g1Trow_of_val v 16 (by omega) (by omega) (hTrow 16 (by omega) (by omega)))
        (g1Trow_of_val v 17 (by omega) (by omega) (hTrow 17 (by omega) (by omega)))
        (g1Trow_of_val v 18 (by omega) (by omega) (hTrow 18 (by omega) (by omega)))
        (g1Trow_of_val v 19 (by omega) (by omega) (hTrow 19 (by omega) (by omega)))
        (g1Trow_of_val v 20 (by omega) (by omega) (hTrow 20 (by omega) (by omega)))
        (g1Trow_of_val v 21 (by omega) (by omega) (hTrow 21 (by omega) (by omega)))
        (g1Trow_of_val v 22 (by omega) (by omega) (hTrow 22 (by omega) (by omega)))
        (g1Trow_of_val v 23 (by omega) (by omega) (hTrow 23 (by omega) (by omega)))
        (g1Trow_of_val v 24 (by omega) (by omega) (hTrow 24 (by omega) (by omega)))
        (g1TKrow_of_val v 25 (by omega) (by omega) (hTKrow (by omega)))
      )
  · exact g1_G_of_branch o g g1Cert26 g1Cert26_branchOK g1Cert26_externalOK
      (g1Cert26_ass_holds v
        hrow_q1
        hrow_q02
        hrow_C
        hrow_cb30
        hrow_cb31
        (g1Irow_of_val v 14 (by omega) (by omega) (hIrow 14 (by omega) (by omega)))
        (g1Irow_of_val v 15 (by omega) (by omega) (hIrow 15 (by omega) (by omega)))
        (g1Irow_of_val v 16 (by omega) (by omega) (hIrow 16 (by omega) (by omega)))
        (g1Irow_of_val v 17 (by omega) (by omega) (hIrow 17 (by omega) (by omega)))
        (g1Irow_of_val v 18 (by omega) (by omega) (hIrow 18 (by omega) (by omega)))
        (g1Irow_of_val v 19 (by omega) (by omega) (hIrow 19 (by omega) (by omega)))
        (g1Irow_of_val v 20 (by omega) (by omega) (hIrow 20 (by omega) (by omega)))
        (g1Irow_of_val v 21 (by omega) (by omega) (hIrow 21 (by omega) (by omega)))
        (g1Irow_of_val v 22 (by omega) (by omega) (hIrow 22 (by omega) (by omega)))
        (g1Irow_of_val v 23 (by omega) (by omega) (hIrow 23 (by omega) (by omega)))
        (g1Irow_of_val v 24 (by omega) (by omega) (hIrow 24 (by omega) (by omega)))
        (g1Irow_of_val v 25 (by omega) (by omega) (hIrow 25 (by omega) (by omega)))
        (g1Irow_of_val v 26 (by omega) (by omega) (hIrow 26 (by omega) (by omega)))
        (g1Trow_of_val v 14 (by omega) (by omega) (hTrow 14 (by omega) (by omega)))
        (g1Trow_of_val v 15 (by omega) (by omega) (hTrow 15 (by omega) (by omega)))
        (g1Trow_of_val v 16 (by omega) (by omega) (hTrow 16 (by omega) (by omega)))
        (g1Trow_of_val v 17 (by omega) (by omega) (hTrow 17 (by omega) (by omega)))
        (g1Trow_of_val v 18 (by omega) (by omega) (hTrow 18 (by omega) (by omega)))
        (g1Trow_of_val v 19 (by omega) (by omega) (hTrow 19 (by omega) (by omega)))
        (g1Trow_of_val v 20 (by omega) (by omega) (hTrow 20 (by omega) (by omega)))
        (g1Trow_of_val v 21 (by omega) (by omega) (hTrow 21 (by omega) (by omega)))
        (g1Trow_of_val v 22 (by omega) (by omega) (hTrow 22 (by omega) (by omega)))
        (g1Trow_of_val v 23 (by omega) (by omega) (hTrow 23 (by omega) (by omega)))
        (g1Trow_of_val v 24 (by omega) (by omega) (hTrow 24 (by omega) (by omega)))
        (g1Trow_of_val v 25 (by omega) (by omega) (hTrow 25 (by omega) (by omega)))
        (g1TKrow_of_val v 26 (by omega) (by omega) (hTKrow (by omega)))
      )
  · exact g1_G_of_branch o g g1Cert27 g1Cert27_branchOK g1Cert27_externalOK
      (g1Cert27_ass_holds v
        hrow_q1
        hrow_q02
        hrow_C
        hrow_cb30
        hrow_cb31
        (g1Irow_of_val v 14 (by omega) (by omega) (hIrow 14 (by omega) (by omega)))
        (g1Irow_of_val v 15 (by omega) (by omega) (hIrow 15 (by omega) (by omega)))
        (g1Irow_of_val v 16 (by omega) (by omega) (hIrow 16 (by omega) (by omega)))
        (g1Irow_of_val v 17 (by omega) (by omega) (hIrow 17 (by omega) (by omega)))
        (g1Irow_of_val v 18 (by omega) (by omega) (hIrow 18 (by omega) (by omega)))
        (g1Irow_of_val v 19 (by omega) (by omega) (hIrow 19 (by omega) (by omega)))
        (g1Irow_of_val v 20 (by omega) (by omega) (hIrow 20 (by omega) (by omega)))
        (g1Irow_of_val v 21 (by omega) (by omega) (hIrow 21 (by omega) (by omega)))
        (g1Irow_of_val v 22 (by omega) (by omega) (hIrow 22 (by omega) (by omega)))
        (g1Irow_of_val v 23 (by omega) (by omega) (hIrow 23 (by omega) (by omega)))
        (g1Irow_of_val v 24 (by omega) (by omega) (hIrow 24 (by omega) (by omega)))
        (g1Irow_of_val v 25 (by omega) (by omega) (hIrow 25 (by omega) (by omega)))
        (g1Irow_of_val v 26 (by omega) (by omega) (hIrow 26 (by omega) (by omega)))
        (g1Irow_of_val v 27 (by omega) (by omega) (hIrow 27 (by omega) (by omega)))
        (g1Trow_of_val v 14 (by omega) (by omega) (hTrow 14 (by omega) (by omega)))
        (g1Trow_of_val v 15 (by omega) (by omega) (hTrow 15 (by omega) (by omega)))
        (g1Trow_of_val v 16 (by omega) (by omega) (hTrow 16 (by omega) (by omega)))
        (g1Trow_of_val v 17 (by omega) (by omega) (hTrow 17 (by omega) (by omega)))
        (g1Trow_of_val v 18 (by omega) (by omega) (hTrow 18 (by omega) (by omega)))
        (g1Trow_of_val v 19 (by omega) (by omega) (hTrow 19 (by omega) (by omega)))
        (g1Trow_of_val v 20 (by omega) (by omega) (hTrow 20 (by omega) (by omega)))
        (g1Trow_of_val v 21 (by omega) (by omega) (hTrow 21 (by omega) (by omega)))
        (g1Trow_of_val v 22 (by omega) (by omega) (hTrow 22 (by omega) (by omega)))
        (g1Trow_of_val v 23 (by omega) (by omega) (hTrow 23 (by omega) (by omega)))
        (g1Trow_of_val v 24 (by omega) (by omega) (hTrow 24 (by omega) (by omega)))
        (g1Trow_of_val v 25 (by omega) (by omega) (hTrow 25 (by omega) (by omega)))
        (g1Trow_of_val v 26 (by omega) (by omega) (hTrow 26 (by omega) (by omega)))
        (g1TKrow_of_val v 27 (by omega) (by omega) (hTKrow (by omega)))
      )
  · exact g1_G_of_branch o g g1Cert28 g1Cert28_branchOK g1Cert28_externalOK
      (g1Cert28_ass_holds v
        hrow_q1
        hrow_q02
        hrow_C
        hrow_cb30
        hrow_cb31
        (g1Irow_of_val v 14 (by omega) (by omega) (hIrow 14 (by omega) (by omega)))
        (g1Irow_of_val v 15 (by omega) (by omega) (hIrow 15 (by omega) (by omega)))
        (g1Irow_of_val v 16 (by omega) (by omega) (hIrow 16 (by omega) (by omega)))
        (g1Irow_of_val v 17 (by omega) (by omega) (hIrow 17 (by omega) (by omega)))
        (g1Irow_of_val v 18 (by omega) (by omega) (hIrow 18 (by omega) (by omega)))
        (g1Irow_of_val v 19 (by omega) (by omega) (hIrow 19 (by omega) (by omega)))
        (g1Irow_of_val v 20 (by omega) (by omega) (hIrow 20 (by omega) (by omega)))
        (g1Irow_of_val v 21 (by omega) (by omega) (hIrow 21 (by omega) (by omega)))
        (g1Irow_of_val v 22 (by omega) (by omega) (hIrow 22 (by omega) (by omega)))
        (g1Irow_of_val v 23 (by omega) (by omega) (hIrow 23 (by omega) (by omega)))
        (g1Irow_of_val v 24 (by omega) (by omega) (hIrow 24 (by omega) (by omega)))
        (g1Irow_of_val v 25 (by omega) (by omega) (hIrow 25 (by omega) (by omega)))
        (g1Irow_of_val v 26 (by omega) (by omega) (hIrow 26 (by omega) (by omega)))
        (g1Irow_of_val v 27 (by omega) (by omega) (hIrow 27 (by omega) (by omega)))
        (g1Irow_of_val v 28 (by omega) (by omega) (hIrow 28 (by omega) (by omega)))
        (g1Trow_of_val v 14 (by omega) (by omega) (hTrow 14 (by omega) (by omega)))
        (g1Trow_of_val v 15 (by omega) (by omega) (hTrow 15 (by omega) (by omega)))
        (g1Trow_of_val v 16 (by omega) (by omega) (hTrow 16 (by omega) (by omega)))
        (g1Trow_of_val v 17 (by omega) (by omega) (hTrow 17 (by omega) (by omega)))
        (g1Trow_of_val v 18 (by omega) (by omega) (hTrow 18 (by omega) (by omega)))
        (g1Trow_of_val v 19 (by omega) (by omega) (hTrow 19 (by omega) (by omega)))
        (g1Trow_of_val v 20 (by omega) (by omega) (hTrow 20 (by omega) (by omega)))
        (g1Trow_of_val v 21 (by omega) (by omega) (hTrow 21 (by omega) (by omega)))
        (g1Trow_of_val v 22 (by omega) (by omega) (hTrow 22 (by omega) (by omega)))
        (g1Trow_of_val v 23 (by omega) (by omega) (hTrow 23 (by omega) (by omega)))
        (g1Trow_of_val v 24 (by omega) (by omega) (hTrow 24 (by omega) (by omega)))
        (g1Trow_of_val v 25 (by omega) (by omega) (hTrow 25 (by omega) (by omega)))
        (g1Trow_of_val v 26 (by omega) (by omega) (hTrow 26 (by omega) (by omega)))
        (g1Trow_of_val v 27 (by omega) (by omega) (hTrow 27 (by omega) (by omega)))
      )

/-! ## Reverse direction: `G1 => F1` -/

theorem g1_rev_ass_holds (o : Output) (g : W40)
    (hG1 : G o g (1 : Fin 10) = true) :
    ∀ j (hj : j < g1RevAss.length),
      wireParity (diffVal (evalCircuit o g) (evalCircuit o (g ^^^ atom 1)))
        g1RevAss[j].row = g1RevAss[j].cons := by
  let v := evalCircuit o g
  let v' := evalCircuit o (g ^^^ atom 1)
  let d := diffVal v v'
  have hG := hG1
  rw [G_eq_and_beq] at hG
  simp only [Bool.and_eq_true, beq_iff_eq] at hG
  obtain ⟨hloEq, hhiEq⟩ := hG
  have hstate_lo : ∀ i : Fin 64, d (wire .S1_lo i) = false := by
    intro i
    have h := congrArg (fun x : W64 => x.getLsbD i.val) hloEq
    rw [wireWord_getLsbD_nat v' .S1_lo i.val i.isLt,
      wireWord_getLsbD_nat v .S1_lo i.val i.isLt] at h
    change (v' (wire .S1_lo i) = v (wire .S1_lo i)) at h
    unfold d diffVal
    rw [h]
    simp
  have hstate_hi : ∀ i : Fin 64, d (wire .S1_hi i) = false := by
    intro i
    have h := congrArg (fun x : W64 => x.getLsbD i.val) hhiEq
    rw [wireWord_getLsbD_nat v' .S1_hi i.val i.isLt,
      wireWord_getLsbD_nat v .S1_hi i.val i.isLt] at h
    change (v' (wire .S1_hi i) = v (wire .S1_hi i)) at h
    unfold d diffVal
    rw [h]
    simp
  have ho1 : ∀ i : Fin 64, v (wire .S1_out i) = v' (wire .S1_out i) := by
    intro i
    have h1 := wireWord_getLsbD (evalCircuit o g) .S1_out i
    rw [evalCircuit_out1 o g] at h1
    have h2 := wireWord_getLsbD (evalCircuit o (g ^^^ atom 1)) .S1_out i
    rw [evalCircuit_out1 o (g ^^^ atom 1)] at h2
    exact h1.symm.trans h2
  have ho2 : ∀ i : Fin 64, v (wire .S2_out i) = v' (wire .S2_out i) := by
    intro i
    have h1 := wireWord_getLsbD (evalCircuit o g) .S2_out i
    rw [evalCircuit_out2 o g] at h1
    have h2 := wireWord_getLsbD (evalCircuit o (g ^^^ atom 1)) .S2_out i
    rw [evalCircuit_out2 o (g ^^^ atom 1)] at h2
    exact h1.symm.trans h2
  have hpin : ∀ p ∈ guessPins, d p.wire = (atom 1).getLsbD p.bit.val := by
    intro p hp
    have hp1 := pin_values_of_pinMatch o g p hp
    have hp2 := pin_values_of_pinMatch o (g ^^^ atom 1) p hp
    change (evalCircuit o g p.wire ^^ evalCircuit o (g ^^^ atom 1) p.wire) =
      (atom 1).getLsbD p.bit.val
    rw [hp1, hp2, BitVec.getLsbD_xor]
    simp [Bool.xor_assoc]
  have hstateAss : ∀ e ∈ g1RevStateAss, wireParity d e.row = e.cons := by
    intro e he
    unfold g1RevStateAss at he
    rw [List.mem_append] at he
    rcases he with he | he
    · rw [List.mem_map] at he
      rcases he with ⟨i, _, rfl⟩
      simp [wireParity_bitOfWire, hstate_lo i]
    · rw [List.mem_map] at he
      rcases he with ⟨i, _, rfl⟩
      simp [wireParity_bitOfWire, hstate_hi i]
  have houtAss : ∀ e ∈ g1RevOutAss, wireParity d e.row = e.cons := by
    intro e he
    unfold g1RevOutAss at he
    rw [List.mem_append] at he
    rcases he with he | he
    · rw [List.mem_map] at he
      rcases he with ⟨i, _, rfl⟩
      have hz : d (wire .S1_out i) = false := by
        change (v (wire .S1_out i) ^^ v' (wire .S1_out i)) = false
        rw [ho1 i]
        simp
      simp [wireParity_bitOfWire, hz]
    · rw [List.mem_map] at he
      rcases he with ⟨i, _, rfl⟩
      have hz : d (wire .S2_out i) = false := by
        change (v (wire .S2_out i) ^^ v' (wire .S2_out i)) = false
        rw [ho2 i]
        simp
      simp [wireParity_bitOfWire, hz]
  have hpinAss : ∀ e ∈ g1RevPinAss, wireParity d e.row = e.cons := by
    intro e he
    unfold g1RevPinAss at he
    rw [List.mem_map] at he
    rcases he with ⟨p, hp, rfl⟩
    have hpz := hpin p hp
    simp [wireParity_bitOfWire, hpz]
  intro j hj
  have hmem : g1RevAss[j] ∈ g1RevAss := List.mem_iff_getElem.mpr ⟨j, hj, rfl⟩
  unfold g1RevAss at hmem
  rw [List.mem_append] at hmem
  rw [List.mem_append] at hmem
  rcases hmem with (hmem | hmem) | hmem
  · exact hstateAss _ hmem
  · exact houtAss _ hmem
  · exact hpinAss _ hmem

/-! ## The reverse closure facts and the majority derivative chain -/

theorem g1_reverse_closure (o : Output) (g : W40)
    (hG1 : G o g (1 : Fin 10) = true) :
    let v := evalCircuit o g
    let v' := evalCircuit o (g ^^^ atom 1)
    let d := diffVal v v'
    (d (wire .S1_cb 30) = true ∧ d (wire .S1_cb 31) = true ∧
      d (wire .S1_cb 29) = true ∧ d (wire .S1_is 13) = true ∧
      d (wire .S1_is 14) = true ∧ d (wire .S1_is 15) = true ∧
      d (wire .S1_ca 14) = true ∧
      (d (wire .S1_ca 15) ^^ d (wire .S1_cb 32)) = false ∧
      d (wire .S1_lo 30) = false ∧ d (wire .S1_lo 31) = false ∧
      d (wire .S1_lo 32) = false ∧ d (wire .S1_lo 15) = false ∧
      d (wire .S1_hi 15) = false) := by
  intro v v' d
  have hassRev := g1_rev_ass_holds o g hG1
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v :=
    evalCircuit_satisfies o g
  have hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v' :=
    evalCircuit_satisfies o (g ^^^ atom 1)
  have hgates : ∀ (ii : Nat) (gg : Gate) (rr : BitVec 768),
      CutsetCircuit[ii]? = some gg → linearRow? gg = some rr →
      wireParity d rr = false := by
    intro ii gg rr hg hr
    have hmem := List.mem_of_getElem? hg
    rw [wireParity_diff, wireParity_linearRow_of_sat (hv gg hmem) hr,
      wireParity_linearRow_of_sat (hv' gg hmem) hr]
    simp
  have h1 : d (wire .S1_cb 30) = true := by
    have h := refsOK_sound d CutsetCircuit g1RevAss hgates hassRev _ _ _ g1RevOK_cb30
    simpa [wireParity_bitOfWire] using h
  have h2 : d (wire .S1_cb 31) = true := by
    have h := refsOK_sound d CutsetCircuit g1RevAss hgates hassRev _ _ _ g1RevOK_cb31
    simpa [wireParity_bitOfWire] using h
  have h3 : d (wire .S1_cb 29) = true := by
    have h := refsOK_sound d CutsetCircuit g1RevAss hgates hassRev _ _ _ g1RevOK_cb29
    simpa [wireParity_bitOfWire] using h
  have h4 : d (wire .S1_is 13) = true := by
    have h := refsOK_sound d CutsetCircuit g1RevAss hgates hassRev _ _ _ g1RevOK_is13
    simpa [wireParity_bitOfWire] using h
  have h5 : d (wire .S1_is 14) = true := by
    have h := refsOK_sound d CutsetCircuit g1RevAss hgates hassRev _ _ _ g1RevOK_is14
    simpa [wireParity_bitOfWire] using h
  have h6 : d (wire .S1_is 15) = true := by
    have h := refsOK_sound d CutsetCircuit g1RevAss hgates hassRev _ _ _ g1RevOK_is15
    simpa [wireParity_bitOfWire] using h
  have h7 : d (wire .S1_ca 14) = true := by
    have h := refsOK_sound d CutsetCircuit g1RevAss hgates hassRev _ _ _ g1RevOK_ca14
    simpa [wireParity_bitOfWire] using h
  have h8 : (d (wire .S1_ca 15) ^^ d (wire .S1_cb 32)) = false := by
    have h := refsOK_sound d CutsetCircuit g1RevAss hgates hassRev _ _ _ g1RevOK_ca15cb32
    simpa [wireParity_xor, wireParity_bitOfWire, wire] using h
  have h9 : d (wire .S1_lo 30) = false := by
    have h := refsOK_sound d CutsetCircuit g1RevAss hgates hassRev _ _ _ g1RevOK_lo30
    simpa [wireParity_bitOfWire] using h
  have h10 : d (wire .S1_lo 31) = false := by
    have h := refsOK_sound d CutsetCircuit g1RevAss hgates hassRev _ _ _ g1RevOK_lo31
    simpa [wireParity_bitOfWire] using h
  have h11 : d (wire .S1_lo 32) = false := by
    have h := refsOK_sound d CutsetCircuit g1RevAss hgates hassRev _ _ _ g1RevOK_lo32
    simpa [wireParity_bitOfWire] using h
  have h12 : d (wire .S1_lo 15) = false := by
    have h := refsOK_sound d CutsetCircuit g1RevAss hgates hassRev _ _ _ g1RevOK_lo15
    simpa [wireParity_bitOfWire] using h
  have h13 : d (wire .S1_hi 15) = false := by
    have h := refsOK_sound d CutsetCircuit g1RevAss hgates hassRev _ _ _ g1RevOK_hi15
    simpa [wireParity_bitOfWire] using h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

theorem g1_reverse_F1 (o : Output) (g : W40) (hG1 : G o g (1 : Fin 10) = true) :
    ((!(typeOf o g).C) && q1Bit g &&
      (!(q2Bit g ^^ (typeOf o g).q0))) = true := by
  let v := evalCircuit o g
  let v' := evalCircuit o (g ^^^ atom 1)
  let d := diffVal v v'
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v :=
    evalCircuit_satisfies o g
  have hv' : ∀ g₀ ∈ CutsetCircuit, v' g₀.lhs = g₀.op.eval v' :=
    evalCircuit_satisfies o (g ^^^ atom 1)
  have hcl := g1_reverse_closure o g hG1
  dsimp only at hcl
  rcases hcl with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  have hw30 : v (wire .S1_cb 30) =
      maj3 (v (wire .S1_cb 29)) (v (wire .S1_is 13)) (v (wire .S1_lo 30)) := by
    simpa [GateOp.eval] using hv _ g1_gate_cb30_mem
  have hw30' : v' (wire .S1_cb 30) =
      maj3 (v' (wire .S1_cb 29)) (v' (wire .S1_is 13)) (v' (wire .S1_lo 30)) := by
    simpa [GateOp.eval] using hv' _ g1_gate_cb30_mem
  have hw31 : v (wire .S1_cb 31) =
      maj3 (v (wire .S1_cb 30)) (v (wire .S1_is 14)) (v (wire .S1_lo 31)) := by
    simpa [GateOp.eval] using hv _ g1_gate_cb31_mem
  have hw31' : v' (wire .S1_cb 31) =
      maj3 (v' (wire .S1_cb 30)) (v' (wire .S1_is 14)) (v' (wire .S1_lo 31)) := by
    simpa [GateOp.eval] using hv' _ g1_gate_cb31_mem
  have hw32 : v (wire .S1_cb 32) =
      maj3 (v (wire .S1_cb 31)) (v (wire .S1_is 15)) (v (wire .S1_lo 32)) := by
    simpa [GateOp.eval] using hv _ g1_gate_cb32_mem
  have hw32' : v' (wire .S1_cb 32) =
      maj3 (v' (wire .S1_cb 31)) (v' (wire .S1_is 15)) (v' (wire .S1_lo 32)) := by
    simpa [GateOp.eval] using hv' _ g1_gate_cb32_mem
  have hw15 : v (wire .S1_ca 15) =
      maj3 (v (wire .S1_ca 14)) (v (wire .S1_hi 15)) (v (wire .S1_lo 15)) := by
    simpa [GateOp.eval] using hv _ g1_gate_ca15_mem
  have hw15' : v' (wire .S1_ca 15) =
      maj3 (v' (wire .S1_ca 14)) (v' (wire .S1_hi 15)) (v' (wire .S1_lo 15)) := by
    simpa [GateOp.eval] using hv' _ g1_gate_ca15_mem
  have hder30 := g1_deriv_110 v v' hw30 hw30' h3 h4 h9
  have hCw : (v (wire .S1_cb 29) ^^ v (wire .S1_is 13)) = false := by
    have htmp : (v (wire .S1_cb 29) ^^ v (wire .S1_is 13) ^^ true) = true := by
      rw [← hder30]
      exact h1
    cases hA : v (wire .S1_cb 29) <;> cases hB : v (wire .S1_is 13) <;> simp_all
  have hcb29eq : v (wire .S1_cb 29) = v (wire .S1_is 13) :=
    g1_bool_eq_of_xor_false hCw
  have hder31 := g1_deriv_110 v v' hw31 hw31' h1 h5 h10
  have h30eq14xor : (v (wire .S1_cb 30) ^^ v (wire .S1_is 14)) = false := by
    have htmp : (v (wire .S1_cb 30) ^^ v (wire .S1_is 14) ^^ true) = true := by
      rw [← hder31]
      exact h2
    cases hA : v (wire .S1_cb 30) <;> cases hB : v (wire .S1_is 14) <;> simp_all
  have hcb30eq14 : v (wire .S1_cb 30) = v (wire .S1_is 14) :=
    g1_bool_eq_of_xor_false h30eq14xor
  have hcb30_eq_cb29 : v (wire .S1_cb 30) = v (wire .S1_cb 29) := by
    rw [hw30, ← hcb29eq]
    cases hA : v (wire .S1_cb 29) <;> cases hB : v (wire .S1_lo 30) <;>
      simp [maj3]
  have hcb31_eq14 : v (wire .S1_cb 31) = v (wire .S1_is 14) := by
    rw [hw31, ← hcb30eq14]
    cases hA : v (wire .S1_cb 30) <;> cases hB : v (wire .S1_lo 31) <;>
      simp [maj3]
  have his13_eq_is14 : v (wire .S1_is 13) = v (wire .S1_is 14) :=
    hcb29eq.symm.trans (hcb30_eq_cb29.symm.trans hcb30eq14)
  have hder32 := g1_deriv_110 v v' hw32 hw32' h2 h6 h11
  have hder15 := g1_deriv_100 v v' hw15 hw15' h7 h13 h12
  have hT14 : wireParity v
      (bitOfWire (wire .S1_ca 14) ^^^ bitOfWire (wire .S1_is 15) ^^^
        bitOfWire (wire .S1_lo 15) ^^^ bitOfWire (wire .S1_hi 15)) = false :=
    g1Tlin v hv 14 (by omega) (by omega)
  have hT14' : (v (wire .S1_ca 14) ^^ v (wire .S1_is 15) ^^
      v (wire .S1_lo 15) ^^ v (wire .S1_hi 15)) = false := by
    simpa [wireParity_xor, wireParity_bitOfWire, wire] using hT14
  have hT14eq : (v (wire .S1_hi 15) ^^ v (wire .S1_lo 15)) =
      (v (wire .S1_ca 14) ^^ v (wire .S1_is 15)) := by
    have hre : ((v (wire .S1_ca 14) ^^ v (wire .S1_is 15)) ^^
        (v (wire .S1_lo 15) ^^ v (wire .S1_hi 15))) = false := by
      simpa [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm] using hT14'
    have heq := g1_bool_eq_of_xor_false hre
    rw [heq, Bool.xor_comm]
  have hcb32eq : diffVal v v' (wire .S1_cb 32) =
      (v (wire .S1_is 14) ^^ v (wire .S1_is 15) ^^ true) := by
    rw [hder32, hcb31_eq14]
  have hq1w : (v (wire .S1_ca 14) ^^ v (wire .S1_is 14)) = true := by
    have hdeq : diffVal v v' (wire .S1_ca 15) =
        diffVal v v' (wire .S1_cb 32) :=
      g1_bool_eq_of_xor_false h8
    rw [hder15, hcb32eq, hT14eq] at hdeq
    cases hA : v (wire .S1_ca 14) <;> cases hB : v (wire .S1_is 14) <;>
      cases hC : v (wire .S1_is 15) <;> simp_all
  have hq1 : q1Bit g = true := by
    rw [g1_q1_wire o g]
    exact hq1w
  have hout30 : v (wire .S1_out 30) = o.1.getLsbD 30 := by
    have h := wireWord_getLsbD (evalCircuit o g) .S1_out 30
    rw [evalCircuit_out1 o g] at h
    exact h.symm
  have hCbase := baseline_C v g o hv (pin_values_of_pinMatch o g) hout30
  have hC : (typeOf o g).C = false := by
    change (bitParity g [11, 15] ^^ o.1.getLsbD 30) = false
    rw [← hCbase]
    exact hCw
  have hgate13 : v (wire .S1_is 13) =
      (v (wire .S2_hi 41) ^^ v (wire .S1_ca 12)) := by
    simpa [GateOp.eval] using hv _ g1_gate_is13_mem
  have hq0q2 : (q0Bit g ^^ q2Bit g) = false := by
    rw [g1_q0_wire o g, g1_q2_wire o g]
    change (v (wire .S2_hi 41) ^^
      (v (wire .S1_ca 12) ^^ v (wire .S1_is 14))) = false
    rw [← his13_eq_is14, hgate13]
    simp [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]
  have hq02 : (q2Bit g ^^ (typeOf o g).q0) = false := by
    have h := hq0q2
    rw [Bool.xor_comm] at h
    simpa [typeOf] using h
  simp [hC, hq1, hq02]


/-! ## The exact pointwise atom-1 identity -/

def g1Kaux (T : Nat → Bool) : Nat → Nat → Nat
  | k, 0 => k
  | k, n + 1 => if T k then g1Kaux T (k + 1) n else k

theorem g1Kaux_spec (T : Nat → Bool) :
    ∀ n k, k ≤ g1Kaux T k n ∧ g1Kaux T k n ≤ k + n ∧
      (∀ j, k ≤ j → j < g1Kaux T k n → T j = true) ∧
      (g1Kaux T k n < k + n → T (g1Kaux T k n) = false) := by
  intro n
  induction n with
  | zero =>
      intro k
      dsimp only [g1Kaux]
      refine ⟨Nat.le_refl k, by omega, ?_, by omega⟩
      intro j hj hjk
      omega
  | succ n ih =>
      intro k
      dsimp only [g1Kaux]
      cases hTk : T k with
      | false =>
          simp only [hTk, Bool.false_eq_true, if_false]
          refine ⟨Nat.le_refl k, by omega, ?_, ?_⟩
          · intro j hj hjk
            omega
          · intro _
            simpa using hTk
      | true =>
          simp only [hTk, if_true]
          have ih' := ih (k + 1)
          obtain ⟨h1, h2, h3, h4⟩ := ih'
          refine ⟨?_, ?_, ?_, ?_⟩
          · omega
          · omega
          · intro j hj hjk
            by_cases hjeq : j = k
            · subst hjeq
              exact hTk
            · exact h3 j (by omega) hjk
          · intro hlt
            exact h4 (by omega)

theorem G1_exact_kernel (o : Output) (g : W40) :
    G o g (1 : Fin 10) =
      ((!(typeOf o g).C) && q1Bit g &&
        (!(q2Bit g ^^ (typeOf o g).q0))) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hG1
    exact g1_reverse_F1 o g hG1
  · intro hF1
    let T : Nat → Bool := g1Tval (evalCircuit o g)
    let K : Nat := g1Kaux T 14 14
    have hspec := g1Kaux_spec T 14 14
    obtain ⟨hK14, hK28raw, hTtrue, hTfalse⟩ := hspec
    have hK28 : K ≤ 28 := by omega
    have hTlt : ∀ j, 14 ≤ j → j < K → g1Tval (evalCircuit o g) j = true :=
      fun j hj14 hjK => hTtrue j hj14 hjK
    have hTK : K < 28 → g1Tval (evalCircuit o g) K = false := by
      intro hKlt
      exact hTfalse (by omega)
    exact g1_branch_good o g K hK14 hK28 hTlt hTK hF1

theorem G1_exact_kernel_compat (o : Output) (g : W40) :
    G o g (1 : Fin 10) =
      ((!(typeOf o g).C) && q1Bit g &&
        (!(q2Bit g ^^ (typeOf o g).q0))) :=
  G1_exact_kernel o g

end XSinV.Opt.KActivityKernel
