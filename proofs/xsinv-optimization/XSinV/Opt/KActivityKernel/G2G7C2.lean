import XSinV.Opt.KActivityKernel.G2G7BranchAll
import XSinV.Opt.KActivityKernel.Reduce
import XSinV.Circuit.S2Kernel

/-!
# C2 sufficiency for atoms 2 and 7

The 17 affine branch certificates in `G2G7BranchData` are proved sound by the
checked `branchOK` validator.  This file turns a passing branch into the
state-preservation statement `G o g a`, and packages the external-input
(runGates) reconstruction.
-/

namespace XSinV.Opt.KActivityKernel.G2G7

open XSinV

/-- Atom attached to a C2 branch certificate: K≤16 selects atom 2, otherwise 7. -/
def branchAtom (c : BranchCert) : Fin 10 :=
  if c.k ≤ 16 then (2 : Fin 10) else (7 : Fin 10)

def c2StateOK (c : BranchCert) : Bool :=
  (List.finRange 64).all (fun i =>
    !deltaAt c.delta (wire .S1_lo i) && !deltaAt c.delta (wire .S1_hi i))

def c2OutOK (c : BranchCert) : Bool :=
  (List.finRange 64).all (fun i =>
    !deltaAt c.delta (wire .S1_out i) && !deltaAt c.delta (wire .S2_out i))

def c2PinOK (a : Fin 10) (c : BranchCert) : Bool :=
  guessPins.all (fun p =>
    deltaAt c.delta p.wire == (atom a).getLsbD p.bit.val)

def c2ExternalOK (c : BranchCert) : Bool :=
  c2StateOK c && c2OutOK c && c2PinOK (branchAtom c) c

set_option maxRecDepth 1000000 in
theorem g2g7ExternalOK_true : g2g7Branches.all c2ExternalOK = true := by
  decide

theorem c2ExternalOK_of_mem {c : BranchCert} (hc : c ∈ g2g7Branches) :
    c2ExternalOK c = true :=
  (List.all_eq_true.mp g2g7ExternalOK_true) c hc

theorem c2StateOK_lo {c : BranchCert} (h : c2StateOK c = true) (i : Fin 64) :
    deltaAt c.delta (wire .S1_lo i) = false := by
  unfold c2StateOK at h
  rw [List.all_eq_true] at h
  have hh := h i (List.mem_finRange i)
  rw [Bool.and_eq_true] at hh
  simpa using hh.1

theorem c2StateOK_hi {c : BranchCert} (h : c2StateOK c = true) (i : Fin 64) :
    deltaAt c.delta (wire .S1_hi i) = false := by
  unfold c2StateOK at h
  rw [List.all_eq_true] at h
  have hh := h i (List.mem_finRange i)
  rw [Bool.and_eq_true] at hh
  simpa using hh.2

theorem c2OutOK_lo {c : BranchCert} (h : c2OutOK c = true) (i : Fin 64) :
    deltaAt c.delta (wire .S1_out i) = false := by
  unfold c2OutOK at h
  rw [List.all_eq_true] at h
  have hh := h i (List.mem_finRange i)
  rw [Bool.and_eq_true] at hh
  simpa using hh.1

theorem c2OutOK_out2 {c : BranchCert} (h : c2OutOK c = true) (i : Fin 64) :
    deltaAt c.delta (wire .S2_out i) = false := by
  unfold c2OutOK at h
  rw [List.all_eq_true] at h
  have hh := h i (List.mem_finRange i)
  rw [Bool.and_eq_true] at hh
  simpa using hh.2

theorem c2PinOK_atom {a : Fin 10} {c : BranchCert} (h : c2PinOK a c = true)
    {p : GuessPin} (hp : p ∈ guessPins) :
    deltaAt c.delta p.wire = (atom a).getLsbD p.bit.val := by
  unfold c2PinOK at h
  rw [List.all_eq_true] at h
  have hh := h p hp
  simpa using hh

/-- A passing branch certificate rewrites the base valuation into the executable
valuation with the atom guess flipped. -/
theorem canonVal_eq_evalCircuit (o : Output) (g : W40) (a : Fin 10) (c : BranchCert)
    (hok : branchOK c = true)
    (hext : c2ExternalOK c = true)
    (ha : branchAtom c = a)
    (hass : ∀ j (hj : j < c.ass.length),
      wireParity (evalCircuit o g) c.ass[j].row = c.ass[j].cons) :
    canonVal (evalCircuit o g) c.delta = evalCircuit o (g ^^^ atom a) := by
  let v := evalCircuit o g
  have hext' := hext
  unfold c2ExternalOK at hext'
  rw [Bool.and_eq_true, Bool.and_eq_true] at hext'
  obtain ⟨⟨hstate, hout⟩, hpin0⟩ := hext'
  have hpin0a : c2PinOK a c = true := by
    simpa [ha] using hpin0
  have hpin : ∀ p ∈ guessPins,
      deltaAt c.delta p.wire = (atom a).getLsbD p.bit.val :=
    fun p hp => c2PinOK_atom hpin0a hp
  have hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v :=
    evalCircuit_satisfies o g
  have hass' : ∀ j (hj : j < c.ass.length), wireParity v c.ass[j].row = c.ass[j].cons :=
    hass
  have hsat : ∀ g₀ ∈ CutsetCircuit,
      canonVal v c.delta g₀.lhs = g₀.op.eval (canonVal v c.delta) :=
    branchOK_canon_satisfies c v hok hv hass'
  have hinit : ∀ x, externalInputB x = true →
      initialValuation o (g ^^^ atom a) x = canonVal v c.delta x := by
    intro x hx
    rcases x with ⟨grp, i⟩
    cases grp with
    | S1_out =>
        rw [initialValuation_out1_bit]
        have hvo : v (wire .S1_out i) = o.1.getLsbD i.val := by
          have h := wireWord_getLsbD (evalCircuit o g) .S1_out i
          rw [evalCircuit_out1 o g] at h
          exact h.symm
        have hz := c2OutOK_lo hout i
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
        have hz := c2OutOK_out2 hout i
        change o.2.getLsbD i.val = (v (wire .S2_out i) ^^
          deltaAt c.delta (wire .S2_out i))
        rw [hvo, hz]
        simp
    | S1_lo | S1_hi | S1_ca | S1_is | S1_cb | S2_lo | S2_hi | S2_ca | S2_is | S2_cb =>
        have hx' := hx
        simp only [externalInputB] at hx'
        have hmem := memWire_eq_true.mp hx'
        rcases List.mem_map.mp hmem with ⟨p, hp, hpeq⟩
        rw [← hpeq, initialValuation_guessPin o (g ^^^ atom a) p hp]
        rw [BitVec.getLsbD_xor]
        have hvpin : v p.wire = g.getLsbD p.bit.val := by
          simpa [v] using evalCircuit_guessPin o g p hp
        have hdpin : deltaAt c.delta p.wire = (atom a).getLsbD p.bit.val :=
          hpin p hp
        change (g.getLsbD p.bit.val ^^ (atom a).getLsbD p.bit.val) =
          (v p.wire ^^ deltaAt c.delta p.wire)
        rw [hvpin, hdpin]
  have hrun := runGates_agree CutsetCircuit [] (initialValuation o (g ^^^ atom a))
    (canonVal v c.delta) hinit (by simp) topoFrom_nil_CutsetCircuit hsat
  funext x
  rcases wire_covered x with hx | hx
  · exact (hrun x (Or.inl hx)).symm
  · exact (hrun x (Or.inr (Or.inr hx))).symm

/-- A branch with state-zero delta proves the atom is active. -/
theorem G_of_branch (o : Output) (g : W40) (a : Fin 10) (c : BranchCert)
    (hok : branchOK c = true)
    (hext : c2ExternalOK c = true)
    (ha : branchAtom c = a)
    (hass : ∀ j (hj : j < c.ass.length),
      wireParity (evalCircuit o g) c.ass[j].row = c.ass[j].cons) :
    G o g a = true := by
  let v := evalCircuit o g
  have hval : canonVal v c.delta = evalCircuit o (g ^^^ atom a) :=
    canonVal_eq_evalCircuit o g a c hok hext ha hass
  have hext' := hext
  unfold c2ExternalOK at hext'
  rw [Bool.and_eq_true, Bool.and_eq_true] at hext'
  obtain ⟨⟨hstate, hout⟩, hpin0⟩ := hext'
  have hloeq : wireWord (evalCircuit o (g ^^^ atom a)) .S1_lo = wireWord v .S1_lo := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [wireWord_getLsbD_nat (evalCircuit o (g ^^^ atom a)) .S1_lo i hi,
      wireWord_getLsbD_nat v .S1_lo i hi]
    have hb := congrFun hval (wire .S1_lo ⟨i, hi⟩)
    have hz := c2StateOK_lo hstate ⟨i, hi⟩
    have hz' : deltaAt c.delta (WireGroup.S1_lo, ⟨i, hi⟩) = false := hz
    calc
      evalCircuit o (g ^^^ atom a) (WireGroup.S1_lo, ⟨i, hi⟩)
          = canonVal v c.delta (WireGroup.S1_lo, ⟨i, hi⟩) := hb.symm
      _ = v (WireGroup.S1_lo, ⟨i, hi⟩) := by simp [canonVal, hz']
  have hhieq : wireWord (evalCircuit o (g ^^^ atom a)) .S1_hi = wireWord v .S1_hi := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [wireWord_getLsbD_nat (evalCircuit o (g ^^^ atom a)) .S1_hi i hi,
      wireWord_getLsbD_nat v .S1_hi i hi]
    have hb := congrFun hval (wire .S1_hi ⟨i, hi⟩)
    have hz := c2StateOK_hi hstate ⟨i, hi⟩
    have hz' : deltaAt c.delta (WireGroup.S1_hi, ⟨i, hi⟩) = false := hz
    calc
      evalCircuit o (g ^^^ atom a) (WireGroup.S1_hi, ⟨i, hi⟩)
          = canonVal v c.delta (WireGroup.S1_hi, ⟨i, hi⟩) := hb.symm
      _ = v (WireGroup.S1_hi, ⟨i, hi⟩) := by simp [canonVal, hz']
  have hrec : recovered o (g ^^^ atom a) = recovered o g := by
    unfold recovered
    dsimp only
    rw [hloeq, hhieq]
  exact (recovered_xor_atom_eq_iff_G o g a).mp hrec

end XSinV.Opt.KActivityKernel.G2G7
