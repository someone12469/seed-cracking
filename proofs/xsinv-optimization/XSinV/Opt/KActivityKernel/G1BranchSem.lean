import XSinV.Opt.KActivityKernel.G1BranchData
import XSinV.Opt.KActivity.Base

/-!
# Soundness of the atom-1 affine branch certificate

The generated data in `G1BranchData.lean` is checked by a small kernel
validator.  For a branch `K` it consists of a candidate wire-difference mask
`delta`, affine branch hypotheses `ass`, and for every nonlinear gate with a
nonzero candidate input difference an affine derivative condition together with
a GF(2) support among the linear gate rows and the assumptions.

The soundness proof is generic: if all conditions check and a valuation `v`
satisfies the 600 gate equations and all branch assumptions, then
`w ↦ v w ^^ delta w` satisfies the circuit.  This will be combined with
`runGates_agree` to show that the actual atom-1 difference vector equals
`delta`.
-/

namespace XSinV.Opt.KActivityKernel

open XSinV

/-- The candidate difference bit at a wire. -/
def deltaAt (delta : List Nat) (w : Wire) : Bool :=
  delta.contains (wireIndex w)

/-- Flip the wires selected by `delta`. -/
def canonVal (v : Valuation) (delta : List Nat) : Valuation :=
  fun w => v w ^^ deltaAt delta w

/-- XOR the linear gate rows and assumption rows selected by `refs`.
The returned pair is `(row, constant)`. -/
def xorRefs (gates : List Gate) (ass : List LinEq) : List LinRef →
    Option (BitVec 768 × Bool)
  | [] => some (0#768, false)
  | .gate i :: rs =>
      match gates[i]? with
      | none => none
      | some g =>
          match linearRow? g with
          | none => none
          | some r =>
              match xorRefs gates ass rs with
              | none => none
              | some rc => some (r ^^^ rc.1, rc.2)
  | .ass j :: rs =>
      match ass[j]? with
      | none => none
      | some e =>
          match xorRefs gates ass rs with
          | none => none
          | some rc => some (e.row ^^^ rc.1, e.cons ^^ rc.2)

/-- Accept a linear-combination support for the affine equation `target = tc`. -/
def refsOK (gates : List Gate) (ass : List LinEq) (refs : List LinRef)
    (target : BitVec 768) (tc : Bool) : Bool :=
  match xorRefs gates ass refs with
  | none => false
  | some rc => (rc.1 == target) && (rc.2 == tc)

theorem xorRefs_sound (v : Valuation) (gates : List Gate) (ass : List LinEq)
    (hgates : ∀ (i : Nat) (g : Gate) (r : BitVec 768), gates[i]? = some g →
      linearRow? g = some r → wireParity v r = false)
    (hass : ∀ j (hj : j < ass.length), wireParity v ass[j].row = ass[j].cons)
    (refs : List LinRef) (rc : BitVec 768 × Bool)
    (h : xorRefs gates ass refs = some rc) :
    wireParity v rc.1 = rc.2 := by
  induction refs generalizing rc with
  | nil =>
      simp only [xorRefs, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact wireParity_zero v
  | cons r rs ih =>
      rcases rc with ⟨ty, tc⟩
      cases r with
      | gate i =>
          unfold xorRefs at h
          cases hg : gates[i]? with
          | none => simp [hg] at h
          | some g =>
              cases hr : linearRow? g with
              | none => simp [hg, hr] at h
              | some rw =>
                  cases hs : xorRefs gates ass rs with
                  | none => simp [hg, hr, hs] at h
                  | some rc2 =>
                      simp only [hg, hr, hs, Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨h1, h2⟩ := h
                      rw [← h1, ← h2, wireParity_xor, hgates i g rw hg hr, Bool.false_xor]
                      exact ih rc2 hs
      | ass j =>
          unfold xorRefs at h
          cases ha : ass[j]? with
          | none => simp [ha] at h
          | some e =>
              cases hs : xorRefs gates ass rs with
              | none => simp [ha, hs] at h
              | some rc2 =>
                  simp only [ha, hs, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨h1, h2⟩ := h
                  have hget := List.getElem?_eq_some_iff.mp ha
                  have hlen : j < ass.length := hget.choose
                  have heq : ass[j] = e := hget.choose_spec
                  have hh := hass j hlen
                  rw [heq] at hh
                  rw [← h1, ← h2, wireParity_xor, ih rc2 hs, hh]

theorem refsOK_sound (v : Valuation) (gates : List Gate) (ass : List LinEq)
    (hgates : ∀ (i : Nat) (g : Gate) (r : BitVec 768), gates[i]? = some g →
      linearRow? g = some r → wireParity v r = false)
    (hass : ∀ j (hj : j < ass.length), wireParity v ass[j].row = ass[j].cons)
    (refs : List LinRef) (target : BitVec 768) (tc : Bool)
    (h : refsOK gates ass refs target tc = true) :
    wireParity v target = tc := by
  unfold refsOK at h
  cases hs : xorRefs gates ass refs with
  | none => simp [hs] at h
  | some rc =>
      simp only [hs, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h1, h2⟩ := h
      rw [← h1, ← h2]
      exact xorRefs_sound v gates ass hgates hass refs rc hs

/-! ## Gate derivative conditions -/

/-- For a nonlinear gate whose candidate input difference is not all zero,
the affine condition on the baseline input values that forces its output
difference to equal the candidate output difference. -/
def gateCond? (delta : List Nat) (g : Gate) : Option (BitVec 768 × Bool) :=
  match g.op with
  | .maj a b c =>
      let da := deltaAt delta a
      let db := deltaAt delta b
      let dc := deltaAt delta c
      if da || db || dc then
        some ((if db ^^ dc then bitOfWire a else 0#768) ^^^
              (if da ^^ dc then bitOfWire b else 0#768) ^^^
              (if da ^^ db then bitOfWire c else 0#768),
              deltaAt delta g.lhs ^^
                ((da && db) ^^ (da && dc) ^^ (db && dc)))
      else none
  | .band a b =>
      let da := deltaAt delta a
      let db := deltaAt delta b
      if da || db then
        some ((if db then bitOfWire a else 0#768) ^^^
              (if da then bitOfWire b else 0#768),
              deltaAt delta g.lhs ^^ (da && db))
      else none
  | _ => none

/-- Conditions for which no branch assumption is needed: linear gates must have
consistent candidate differences, and nonlinear gates with all-zero candidate
input difference must have zero candidate output difference. -/
def gateAutoOK (delta : List Nat) (g : Gate) : Bool :=
  match g.op with
  | .xor xs =>
      deltaAt delta g.lhs == xs.foldl (fun z w => z ^^ deltaAt delta w) false
  | .copy x => deltaAt delta g.lhs == deltaAt delta x
  | .maj a b c =>
      if deltaAt delta a || deltaAt delta b || deltaAt delta c then false
      else deltaAt delta g.lhs == false
  | .band a b =>
      if deltaAt delta a || deltaAt delta b then false
      else deltaAt delta g.lhs == false

/-- No state wire is toggled by the candidate difference mask. -/
def stateDeltaOK (delta : List Nat) : Bool :=
  (List.finRange 64).all (fun i =>
    (!deltaAt delta (wire .S1_lo i)) && (!deltaAt delta (wire .S1_hi i)))

theorem stateDeltaOK_get (delta : List Nat) (h : stateDeltaOK delta = true)
    (i : Fin 64) :
    deltaAt delta (wire .S1_lo i) = false ∧
      deltaAt delta (wire .S1_hi i) = false := by
  unfold stateDeltaOK at h
  rw [List.all_eq_true] at h
  have hi := h i (List.mem_finRange i)
  simpa using hi

/-- Output wires are not toggled by the candidate difference mask. -/
def g1OutOK (c : BranchCert) : Bool :=
  (List.finRange 64).all (fun i =>
    (!deltaAt c.delta (wire .S1_out i)) && (!deltaAt c.delta (wire .S2_out i)))

/-- Guess-pin differences agree with the atom-1 mask. -/
def g1PinOK (c : BranchCert) : Bool :=
  guessPins.all (fun p =>
    deltaAt c.delta p.wire == (atom 1).getLsbD p.bit.val)

/-- All external-input and state requirements on the candidate mask. -/
def g1ExternalOK (c : BranchCert) : Bool :=
  stateDeltaOK c.delta && g1OutOK c && g1PinOK c

theorem g1StateOK_of_external {c : BranchCert} (h : g1ExternalOK c = true)
    (i : Fin 64) :
    deltaAt c.delta (wire .S1_lo i) = false ∧
      deltaAt c.delta (wire .S1_hi i) = false := by
  unfold g1ExternalOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact stateDeltaOK_get c.delta h.1.1 i

theorem g1OutOK_of_external {c : BranchCert} (h : g1ExternalOK c = true)
    (i : Fin 64) :
    deltaAt c.delta (wire .S1_out i) = false ∧
      deltaAt c.delta (wire .S2_out i) = false := by
  unfold g1ExternalOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  unfold g1OutOK at h
  rw [List.all_eq_true] at h
  have hh := h.1.2 i (List.mem_finRange i)
  simpa using hh

theorem g1PinOK_of_external {c : BranchCert} (h : g1ExternalOK c = true)
    {p : GuessPin} (hp : p ∈ guessPins) :
    deltaAt c.delta p.wire = (atom 1).getLsbD p.bit.val := by
  unfold g1ExternalOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  unfold g1PinOK at h
  rw [List.all_eq_true] at h
  have hh := h.2 p hp
  simpa using hh

/-- Affine support check for one recorded nonlinear condition. -/
def condOK (delta : List Nat) (ass : List LinEq) (gc : GateCond) : Bool :=
  match CutsetCircuit[gc.gate]? with
  | none => false
  | some g =>
      match gateCond? delta g with
      | none => false
      | some rc => refsOK CutsetCircuit ass gc.refs rc.1 rc.2

/-- Affine support checks for all recorded nonlinear conditions. -/
def branchCondsOK (c : BranchCert) : Bool :=
  c.conds.all (condOK c.delta c.ass)

/-- Traverse the gate list once; every gate is automatic or has a recorded
nonlinear condition at its index. -/
def branchRangeAux (delta : List Nat) (conds : List GateCond) : Nat → List Gate → Bool
  | _, [] => true
  | i, g :: gs =>
      (gateAutoOK delta g || conds.any (fun gc => decide (gc.gate = i))) &&
        branchRangeAux delta conds (i + 1) gs

/-- Every gate is either automatic or has a recorded nonlinear condition. -/
def branchRangeOK (c : BranchCert) : Bool :=
  branchRangeAux c.delta c.conds 0 CutsetCircuit

theorem branchRangeAux_get (delta : List Nat) (conds : List GateCond) :
    ∀ (l : List Gate) (i : Nat) (g : Gate) (j : Nat),
      branchRangeAux delta conds i l = true → l[j]? = some g →
      (gateAutoOK delta g = true ∨
        conds.any (fun gc => decide (gc.gate = i + j)) = true) := by
  intro l
  induction l with
  | nil => intro i g j h hget; simp at hget
  | cons a as ih =>
      intro i g j h hget
      unfold branchRangeAux at h
      rw [Bool.and_eq_true] at h
      obtain ⟨hhead, htail⟩ := h
      cases j with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          simpa using hhead
      | succ j =>
          simp only [List.getElem?_cons_succ] at hget
          have hh := ih (i + 1) g j htail hget
          have hsum : i + (j + 1) = (i + 1) + j := by omega
          by_cases h1 : gateAutoOK delta g = true
          · exact Or.inl h1
          · rcases hh with hh | hh
            · exact absurd hh h1
            · exact Or.inr (by simpa [hsum] using hh)

/-- The complete per-branch certificate check. -/
def branchOK (c : BranchCert) : Bool :=
  branchCondsOK c && branchRangeOK c && stateDeltaOK c.delta

/-! ## Boolean derivative algebra -/

theorem bool_bne_eq_xor (a b : Bool) : (a != b) = (a ^^ b) := by
  cases a <;> cases b <;> rfl

theorem foldl_xor_shift (f : Wire → Bool) (xs : List Wire) (z : Bool) :
    xs.foldl (fun acc w => acc ^^ f w) z =
      (z ^^ xs.foldl (fun acc w => acc ^^ f w) false) := by
  induction xs generalizing z with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldl_cons]
      rw [ih (z ^^ f a), ih (false ^^ f a)]
      simp only [Bool.false_xor]
      simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

theorem foldl_xor_canon_false (xs : List Wire) (v : Valuation) (delta : List Nat) :
    xs.foldl (fun acc w => acc ^^ (v w ^^ deltaAt delta w)) false =
      ((xs.foldl (fun acc w => acc ^^ v w) false) ^^
        (xs.foldl (fun acc w => acc ^^ deltaAt delta w) false)) := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_shift (fun w => v w ^^ deltaAt delta w) as
          (v a ^^ deltaAt delta a), ih]
      rw [foldl_xor_shift (fun w => v w) as (v a)]
      rw [foldl_xor_shift (fun w => deltaAt delta w) as (deltaAt delta a)]
      simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

theorem foldl_xor_canon (xs : List Wire) (v : Valuation) (delta : List Nat) (z : Bool) :
    xs.foldl (fun acc w => acc ^^ (v w ^^ deltaAt delta w)) z =
      ((xs.foldl (fun acc w => acc ^^ v w) z) ^^
        (xs.foldl (fun acc w => acc ^^ deltaAt delta w) false)) := by
  rw [foldl_xor_shift (fun w => v w ^^ deltaAt delta w) xs z]
  rw [foldl_xor_shift (fun w => v w) xs z]
  rw [foldl_xor_canon_false xs v delta]
  simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

theorem gateOp_xor_canon (xs : List Wire) (v : Valuation) (delta : List Nat) :
    (GateOp.xor xs).eval (canonVal v delta) =
      (((GateOp.xor xs).eval v) ^^
        (xs.foldl (fun acc w => acc ^^ deltaAt delta w) false)) := by
  simp only [GateOp.eval, canonVal, bool_bne_eq_xor]
  exact foldl_xor_canon xs v delta false

theorem maj3_deriv_affine (a b c da db dc : Bool) :
    (maj3 a b c ^^ maj3 (a ^^ da) (b ^^ db) (c ^^ dc)) =
      (((db ^^ dc) && a) ^^ ((da ^^ dc) && b) ^^ ((da ^^ db) && c) ^^
       ((da && db) ^^ (da && dc) ^^ (db && dc))) := by
  cases a <;> cases b <;> cases c <;> cases da <;> cases db <;> cases dc <;> decide

theorem band_deriv_affine (a b da db : Bool) :
    ((a && b) ^^ ((a ^^ da) && (b ^^ db))) =
      ((db && a) ^^ (da && b) ^^ (da && db)) := by
  cases a <;> cases b <;> cases da <;> cases db <;> decide

theorem wireParity_ite_bitOfWire (v : Valuation) (c : Bool) (w : Wire) :
    wireParity v (if c then bitOfWire w else 0#768) = (c && v w) := by
  cases c <;> simp [wireParity_bitOfWire, wireParity_zero]

/-! ## Soundness of the two gate checks -/

theorem gateAutoOK_sound (v : Valuation) (delta : List Nat) (g : Gate)
    (hauto : gateAutoOK delta g = true)
    (hv : v g.lhs = g.op.eval v) :
    canonVal v delta g.lhs = g.op.eval (canonVal v delta) := by
  rcases g with ⟨lhs, op⟩
  cases op with
  | xor xs =>
      unfold gateAutoOK at hauto
      simp only [beq_iff_eq] at hauto
      have hx := gateOp_xor_canon xs v delta
      rw [hx, ← hv]
      simp only [canonVal, hauto]
  | copy x =>
      unfold gateAutoOK at hauto
      simp only [beq_iff_eq] at hauto
      simp only [GateOp.eval, canonVal] at hv ⊢
      rw [hauto, hv]
  | maj a b c =>
      unfold gateAutoOK at hauto
      cases hd : (deltaAt delta a || deltaAt delta b || deltaAt delta c) with
      | true => simp [hd] at hauto
      | false =>
          simp only [hd, Bool.false_eq_true, if_false, beq_iff_eq] at hauto
          simp only [Bool.or_eq_false_iff] at hd
          obtain ⟨⟨hda, hdb⟩, hdc⟩ := hd
          simp only [GateOp.eval, canonVal, hda, hdb, hdc, Bool.xor_false, hauto]
          exact hv
  | band a b =>
      unfold gateAutoOK at hauto
      cases hd : (deltaAt delta a || deltaAt delta b) with
      | true => simp [hd] at hauto
      | false =>
          simp only [hd, Bool.false_eq_true, if_false, beq_iff_eq] at hauto
          simp only [Bool.or_eq_false_iff] at hd
          obtain ⟨hda, hdb⟩ := hd
          simp only [GateOp.eval, canonVal, hda, hdb, Bool.xor_false, hauto]
          exact hv

theorem gateCond_sound (v : Valuation) (delta : List Nat) (g : Gate)
    (row : BitVec 768) (rhs : Bool)
    (hcond : gateCond? delta g = some (row, rhs))
    (hrow : wireParity v row = rhs)
    (hv : v g.lhs = g.op.eval v) :
    canonVal v delta g.lhs = g.op.eval (canonVal v delta) := by
  rcases g with ⟨lhs, op⟩
  cases op with
  | xor xs => simp [gateCond?] at hcond
  | copy x => simp [gateCond?] at hcond
  | maj a b c =>
      unfold gateCond? at hcond
      cases hd : (deltaAt delta a || deltaAt delta b || deltaAt delta c) with
      | true =>
          simp only [hd, if_true, Option.some.injEq, Prod.mk.injEq] at hcond
          obtain ⟨hr, hc⟩ := hcond
          rw [← hr] at hrow
          rw [← hc] at hrow
          have hcoef : (((deltaAt delta b ^^ deltaAt delta c) && v a) ^^
              ((deltaAt delta a ^^ deltaAt delta c) && v b) ^^
              ((deltaAt delta a ^^ deltaAt delta b) && v c)) =
              (deltaAt delta lhs ^^ ((deltaAt delta a && deltaAt delta b) ^^
                (deltaAt delta a && deltaAt delta c) ^^
                (deltaAt delta b && deltaAt delta c))) := by
            simp only [wireParity_xor, wireParity_ite_bitOfWire] at hrow
            exact hrow
          have hder := maj3_deriv_affine (v a) (v b) (v c)
            (deltaAt delta a) (deltaAt delta b) (deltaAt delta c)
          have hv' : v lhs = maj3 (v a) (v b) (v c) := hv
          have hdEq : (maj3 (v a) (v b) (v c) ^^
              maj3 (v a ^^ deltaAt delta a) (v b ^^ deltaAt delta b)
                (v c ^^ deltaAt delta c)) = deltaAt delta lhs := by
            rw [hder, hcoef]
            simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm,
              Bool.xor_self, Bool.xor_false, Bool.false_xor]
          calc
            canonVal v delta lhs = (v lhs ^^ deltaAt delta lhs) := rfl
            _ = (maj3 (v a) (v b) (v c) ^^ deltaAt delta lhs) := by rw [hv']
            _ = maj3 (v a ^^ deltaAt delta a) (v b ^^ deltaAt delta b)
                  (v c ^^ deltaAt delta c) := by
                rw [← hdEq, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
            _ = GateOp.eval (canonVal v delta) (GateOp.maj a b c) := rfl
      | false => simp [hd] at hcond
  | band a b =>
      unfold gateCond? at hcond
      cases hd : (deltaAt delta a || deltaAt delta b) with
      | true =>
          simp only [hd, if_true, Option.some.injEq, Prod.mk.injEq] at hcond
          obtain ⟨hr, hc⟩ := hcond
          rw [← hr] at hrow
          rw [← hc] at hrow
          have hcoef : ((deltaAt delta b && v a) ^^
              (deltaAt delta a && v b)) =
              (deltaAt delta lhs ^^ (deltaAt delta a && deltaAt delta b)) := by
            simp only [wireParity_xor, wireParity_ite_bitOfWire] at hrow
            exact hrow
          have hder := band_deriv_affine (v a) (v b) (deltaAt delta a) (deltaAt delta b)
          have hv' : v lhs = (v a && v b) := hv
          have hdEq : ((v a && v b) ^^ ((v a ^^ deltaAt delta a) &&
              (v b ^^ deltaAt delta b))) = deltaAt delta lhs := by
            rw [hder, hcoef]
            simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm,
              Bool.xor_self, Bool.xor_false, Bool.false_xor]
          calc
            canonVal v delta lhs = (v lhs ^^ deltaAt delta lhs) := rfl
            _ = ((v a && v b) ^^ deltaAt delta lhs) := by rw [hv']
            _ = ((v a ^^ deltaAt delta a) && (v b ^^ deltaAt delta b)) := by
                rw [← hdEq, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
            _ = GateOp.eval (canonVal v delta) (GateOp.band a b) := rfl
      | false => simp [hd] at hcond

/-! ## From a passing certificate to satisfying the whole circuit -/

theorem branchOK_canon_satisfies (c : BranchCert) (v : Valuation)
    (hok : branchOK c = true)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (hass : ∀ j (hj : j < c.ass.length), wireParity v c.ass[j].row = c.ass[j].cons) :
    ∀ g ∈ CutsetCircuit, canonVal v c.delta g.lhs = g.op.eval (canonVal v c.delta) := by
  intro g hg
  rw [List.mem_iff_getElem] at hg
  rcases hg with ⟨i, hi, rfl⟩
  unfold branchOK at hok
  rw [Bool.and_eq_true, Bool.and_eq_true] at hok
  obtain ⟨⟨hconds, hrange⟩, _hstate⟩ := hok
  have hgget : CutsetCircuit[i]? = some CutsetCircuit[i] := List.getElem?_eq_getElem hi
  have hri := branchRangeAux_get c.delta c.conds CutsetCircuit 0 CutsetCircuit[i] i hrange hgget
  rw [Nat.zero_add] at hri
  rcases hri with hauto | hany
  · exact gateAutoOK_sound v c.delta CutsetCircuit[i] hauto (hv _ (List.mem_iff_getElem.mpr ⟨i, hi, rfl⟩))
  · rw [List.any_eq_true] at hany
    rcases hany with ⟨gc, hgc, hgci⟩
    have hgate : gc.gate = i := by
      rw [decide_eq_true_eq] at hgci
      exact hgci
    unfold branchCondsOK at hconds
    rw [List.all_eq_true] at hconds
    have hcond := hconds gc hgc
    unfold condOK at hcond
    rw [hgate] at hcond
    rw [hgget] at hcond
    cases hc : gateCond? c.delta CutsetCircuit[i] with
    | none => simp [hc] at hcond
    | some rc =>
        simp only [hc] at hcond
        have hrow := refsOK_sound v CutsetCircuit c.ass
          (fun ii gg rr hg' hr' => by
            have hmem : gg ∈ CutsetCircuit := List.mem_of_getElem? hg'
            have hsat := hv gg hmem
            exact wireParity_linearRow_of_sat hsat hr')
          hass gc.refs rc.1 rc.2 hcond
        exact gateCond_sound v c.delta CutsetCircuit[i] rc.1 rc.2 hc hrow
          (hv _ (List.mem_iff_getElem.mpr ⟨i, hi, rfl⟩))

end XSinV.Opt.KActivityKernel
