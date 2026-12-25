import XSinV.Circuit.GF2
import XSinV.Opt.KActivity.Base

/-!
# Soundness of the atom-2/7 C2 affine branch certificate

This is a private copy of the generic branch-certificate checker for the
atom-2/7 C2 certificates.  The data in `G2G7BranchData.lean` are checked by this
small kernel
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

namespace XSinV.Opt.KActivityKernel.G2G7

open XSinV

structure LinEq where
  row : BitVec 768
  cons : Bool
deriving Repr, DecidableEq

inductive LinRef where
  | gate (i : Nat)
  | ass (i : Nat)
deriving Repr, DecidableEq

structure GateCond where
  gate : Nat
  refs : List LinRef
deriving Repr, DecidableEq

structure BranchCert where
  k : Nat
  delta : BitVec 768
  ass : List LinEq
  conds : List GateCond
deriving Repr, DecidableEq

/-- The candidate difference bit at a wire. -/
def deltaAt (delta : BitVec 768) (w : Wire) : Bool :=
  delta.getLsbD (wireIndex w)

/-- Flip the wires selected by `delta`. -/
def canonVal (v : Valuation) (delta : BitVec 768) : Valuation :=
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
def gateCond? (delta : BitVec 768) (g : Gate) : Option (BitVec 768 × Bool) :=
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
def g27GateAutoOK (delta : BitVec 768) (g : Gate) : Bool :=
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

/-- The complete per-branch certificate check. -/
def branchOK (c : BranchCert) : Bool :=
  c.conds.all (fun gc =>
    match CutsetCircuit[gc.gate]? with
    | none => false
    | some g =>
        match gateCond? c.delta g with
        | none => false
        | some rc => refsOK CutsetCircuit c.ass gc.refs rc.1 rc.2) &&
  (List.range CutsetCircuit.length).all (fun i =>
    match CutsetCircuit[i]? with
    | none => false
    | some g => g27GateAutoOK c.delta g ||
      c.conds.any (fun gc => decide (gc.gate = i)))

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

theorem foldl_xor_canon_false (xs : List Wire) (v : Valuation) (delta : BitVec 768) :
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

theorem foldl_xor_canon (xs : List Wire) (v : Valuation) (delta : BitVec 768) (z : Bool) :
    xs.foldl (fun acc w => acc ^^ (v w ^^ deltaAt delta w)) z =
      ((xs.foldl (fun acc w => acc ^^ v w) z) ^^
        (xs.foldl (fun acc w => acc ^^ deltaAt delta w) false)) := by
  rw [foldl_xor_shift (fun w => v w ^^ deltaAt delta w) xs z]
  rw [foldl_xor_shift (fun w => v w) xs z]
  rw [foldl_xor_canon_false xs v delta]
  simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

theorem gateOp_xor_canon (xs : List Wire) (v : Valuation) (delta : BitVec 768) :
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

theorem gateCond_maj_truth (va vb vc da db dc dl : Bool)
    (h : ((((db ^^ dc) && va) ^^ ((da ^^ dc) && vb) ^^ ((da ^^ db) && vc)) =
      (dl ^^ ((da && db) ^^ (da && dc) ^^ (db && dc))))) :
    (maj3 va vb vc ^^ dl) = maj3 (va ^^ da) (vb ^^ db) (vc ^^ dc) := by
  cases va <;> cases vb <;> cases vc <;> cases da <;> cases db <;> cases dc <;>
    cases dl <;> simp_all [maj3]

theorem gateCond_band_truth (va vb da db dl : Bool)
    (h : (((db && va) ^^ (da && vb)) = (dl ^^ (da && db)))) :
    ((va && vb) ^^ dl) = ((va ^^ da) && (vb ^^ db)) := by
  cases va <;> cases vb <;> cases da <;> cases db <;> cases dl <;> simp_all

theorem wireParity_ite_bitOfWire (v : Valuation) (c : Bool) (w : Wire) :
    wireParity v (if c then bitOfWire w else 0#768) = (c && v w) := by
  cases c <;> simp [wireParity_bitOfWire, wireParity_zero]

/-! ## Soundness of the two gate checks -/

theorem g27GateAutoOK_sound (v : Valuation) (delta : BitVec 768) (g : Gate)
    (hauto : g27GateAutoOK delta g = true)
    (hv : v g.lhs = g.op.eval v) :
    canonVal v delta g.lhs = g.op.eval (canonVal v delta) := by
  rcases g with ⟨lhs, op⟩
  cases op with
  | xor xs =>
      unfold g27GateAutoOK at hauto
      simp only [beq_iff_eq] at hauto
      have hx := gateOp_xor_canon xs v delta
      rw [hx, ← hv]
      simp only [canonVal, hauto]
  | copy x =>
      unfold g27GateAutoOK at hauto
      simp only [beq_iff_eq] at hauto
      simp only [GateOp.eval, canonVal] at hv ⊢
      rw [hauto, hv]
  | maj a b c =>
      unfold g27GateAutoOK at hauto
      cases hd : (deltaAt delta a || deltaAt delta b || deltaAt delta c) with
      | true => simp [hd] at hauto
      | false =>
          simp only [hd, Bool.false_eq_true, if_false, beq_iff_eq] at hauto
          simp only [Bool.or_eq_false_iff] at hd
          obtain ⟨⟨hda, hdb⟩, hdc⟩ := hd
          simp only [GateOp.eval, canonVal, hda, hdb, hdc, Bool.xor_false, hauto]
          exact hv
  | band a b =>
      unfold g27GateAutoOK at hauto
      cases hd : (deltaAt delta a || deltaAt delta b) with
      | true => simp [hd] at hauto
      | false =>
          simp only [hd, Bool.false_eq_true, if_false, beq_iff_eq] at hauto
          simp only [Bool.or_eq_false_iff] at hd
          obtain ⟨hda, hdb⟩ := hd
          simp only [GateOp.eval, canonVal, hda, hdb, Bool.xor_false, hauto]
          exact hv

theorem gateCond_sound (v : Valuation) (delta : BitVec 768) (g : Gate)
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
            rw [wireParity_xor, wireParity_xor, wireParity_ite_bitOfWire,
              wireParity_ite_bitOfWire, wireParity_ite_bitOfWire] at hrow
            exact hrow
          simp only [canonVal, GateOp.eval]
          rw [hv]
          exact gateCond_maj_truth (v a) (v b) (v c)
            (deltaAt delta a) (deltaAt delta b) (deltaAt delta c)
            (deltaAt delta lhs) hcoef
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
            rw [wireParity_xor, wireParity_ite_bitOfWire,
              wireParity_ite_bitOfWire] at hrow
            exact hrow
          simp only [canonVal, GateOp.eval]
          rw [hv]
          exact gateCond_band_truth (v a) (v b)
            (deltaAt delta a) (deltaAt delta b) (deltaAt delta lhs) hcoef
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
  rw [Bool.and_eq_true] at hok
  obtain ⟨hconds, hrange⟩ := hok
  rw [List.all_eq_true] at hrange
  have hri := hrange i (List.mem_range.mpr hi)
  have hgget : CutsetCircuit[i]? = some CutsetCircuit[i] := List.getElem?_eq_getElem hi
  rw [hgget] at hri
  rw [Bool.or_eq_true] at hri
  rcases hri with hauto | hany
  · exact g27GateAutoOK_sound v c.delta CutsetCircuit[i] hauto (hv _ (List.mem_iff_getElem.mpr ⟨i, hi, rfl⟩))
  · rw [List.any_eq_true] at hany
    rcases hany with ⟨gc, hgc, hgci⟩
    have hgate : gc.gate = i := by
      rw [decide_eq_true_eq] at hgci
      exact hgci
    rw [List.all_eq_true] at hconds
    have hcond := hconds gc hgc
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

end XSinV.Opt.KActivityKernel.G2G7
