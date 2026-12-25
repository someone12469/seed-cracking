import XSinV.Opt.KActivityKernel.G0Free
import XSinV.Opt.KActivityKernel.Reduce

/-!
# Atom-0 carry-ripple branch certificate

This file defines the data and the kernel checker for the carry-ripple case
analysis which proves the `q3 = 1 → G0` half of the atom-0 activity law.

For a branch with index `K` the candidate toggle vector is

* `S2_ca[k]`, `S2_is[k+1]`, `S2_cb[k+17]` toggled for `32 ≤ k ≤ K` (and no
  other wires), with an optional extra `S2_cb[63]` toggle in the boundary
  branches.

Under the branch hypotheses (`q3 = 1`, the locked-pair invariants `I_j` for the
range where they are used, and the `T_j` values up to the first failure) this
candidate satisfies every gate difference equation.  The checks are
`decide`-style Boolean computations over the frozen gate list; the semantic
soundness proof turns them into `diffVal v v' = δ`.

All definitions and proofs here are kernel-only; no `bv_decide` or new axiom is
used.  The concrete branch data (hypotheses and GF(2) supports) is in
`G0BranchData.lean`.
-/

namespace XSinV.Opt.KActivityKernel

open XSinV

set_option maxRecDepth 1000000

/-- An affine fact about the baseline valuation: `wireParity v row = cons`. -/
abbrev G0Fact := BitVec 768 × Bool

/-- XOR of the singleton rows of a list of wires. -/
def g0Row (ws : List Wire) : BitVec 768 :=
  ws.foldl (fun m w => m ^^^ bitOfWire w) 0#768

theorem g0Row_pair (v : Valuation) (a b : Wire) :
    wireParity v (g0Row [a, b]) = (v a ^^ v b) := by
  simp [g0Row, wireParity_xor, wireParity_bitOfWire]

/-- Wire accessor for a wire index that is only used below 64 in this file. -/
def g0W (grp : WireGroup) (j : Nat) : Wire :=
  if h : j < 64 then wire grp ⟨j, h⟩ else wire grp ⟨0, by decide⟩

theorem g0W_of_lt {grp : WireGroup} {j : Nat} (h : j < 64) :
    g0W grp j = wire grp ⟨j, h⟩ := by
  simp [g0W, h]

/-- Carry-advance bit `T_j = S2_ca[j] xor S2_is[j+1]` at a valuation. -/
def g0T (v : Valuation) (j : Nat) : Bool :=
  v (g0W .S2_ca j) ^^ v (g0W .S2_is (j + 1))

/-- Locked-pair invariant `I_j = S2_ca[j] xor S2_cb[j+17]` at a valuation. -/
def g0I (v : Valuation) (j : Nat) : Bool :=
  v (g0W .S2_ca j) ^^ v (g0W .S2_cb (j + 17))

/-! ## Linear combination soundness over `G0Fact` lists -/

def g0SupXor (facts : List G0Fact) : List Nat → Option G0Fact
  | [] => some (0#768, false)
  | i :: is =>
      match facts[i]? with
      | none => none
      | some f =>
          match g0SupXor facts is with
          | none => none
          | some rc => some (f.1 ^^^ rc.1, f.2 ^^ rc.2)

def g0SupOK (facts : List G0Fact) (ids : List Nat)
    (target : BitVec 768) (tc : Bool) : Bool :=
  match g0SupXor facts ids with
  | none => false
  | some rc => (rc.1 == target) && (rc.2 == tc)

theorem g0SupXor_sound (v : Valuation) (facts : List G0Fact) :
    ∀ (ids : List Nat) (r : BitVec 768) (c : Bool),
      g0SupXor facts ids = some (r, c) →
      (∀ j (hj : j < facts.length), j ∈ ids →
        wireParity v (facts[j].1) = facts[j].2) →
      wireParity v r = c := by
  intro ids
  induction ids with
  | nil =>
      intro r c h _
      simp only [g0SupXor, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact wireParity_zero v
  | cons i is ih =>
      intro r c h hrows
      cases hf : facts[i]? with
      | none => simp [g0SupXor, hf] at h
      | some f =>
          cases hs : g0SupXor facts is with
          | none => simp [g0SupXor, hf, hs] at h
          | some rc =>
              simp only [g0SupXor, hf, hs, Option.some.injEq, Prod.mk.injEq] at h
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

theorem g0SupOK_sound (v : Valuation) (facts : List G0Fact) (ids : List Nat)
    (target : BitVec 768) (tc : Bool)
    (h : g0SupOK facts ids target tc = true)
    (hrows : ∀ j (hj : j < facts.length), j ∈ ids →
      wireParity v (facts[j].1) = facts[j].2) :
    wireParity v target = tc := by
  unfold g0SupOK at h
  cases hs : g0SupXor facts ids with
  | none => simp [hs] at h
  | some rc =>
      rw [hs] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h1, h2⟩ := h
      rw [← h1, ← h2]
      exact g0SupXor_sound v facts ids rc.1 rc.2 hs hrows

/-! ## The linear facts: all XOR/copy gate rows -/

def g0LinearFactsFor (g : Gate) : List G0Fact :=
  match linearRow? g with
  | some r => [(r, false)]
  | none => []

def g0LinearFacts : List G0Fact := CutsetCircuit.flatMap g0LinearFactsFor

theorem g0LinearFacts_sound {v : Valuation}
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    ∀ f ∈ g0LinearFacts, wireParity v f.1 = f.2 := by
  intro f hf
  unfold g0LinearFacts at hf
  rw [List.mem_flatMap] at hf
  obtain ⟨g, hg, hfg⟩ := hf
  unfold g0LinearFactsFor at hfg
  cases hr : linearRow? g with
  | none => simp [hr] at hfg
  | some r =>
      simp [hr] at hfg
      obtain ⟨rfl, rfl⟩ := hfg
      exact wireParity_linearRow_of_sat (hv g hg) hr

/-! ## The candidate toggle vector -/

/-- Candidate toggle vector of the atom-0 ripple branch: the three carry-chain
wires for `32 ≤ k ≤ K`, plus optionally the boundary wire `S2_cb[63]`. -/
def g0Delta (K : Nat) (b63 : Bool) (w : Wire) : Bool :=
  decide ((w.1 = .S2_ca ∧ 32 ≤ w.2.val ∧ w.2.val ≤ K) ∨
          (w.1 = .S2_is ∧ 33 ≤ w.2.val ∧ w.2.val ≤ K + 1) ∨
          (w.1 = .S2_cb ∧ 49 ≤ w.2.val ∧ w.2.val ≤ K + 17) ∨
          (b63 = true ∧ w.1 = .S2_cb ∧ w.2.val = 63))

/-! ## Majority and AND derivative tables -/

/-- Affine derivative form of a majority gate for a fixed input toggle pattern:
`maj(a^da,b^db,c^dc) ^ maj(a,b,c) = wireParity v row ^ const`. -/
def g0MajDeriv (a b c : Wire) (da db dc : Bool) : G0Fact :=
  ((if db ^^ dc then bitOfWire a else 0#768) ^^^
   (if da ^^ dc then bitOfWire b else 0#768) ^^^
   (if da ^^ db then bitOfWire c else 0#768),
   (da && db) ^^ (da && dc) ^^ (db && dc))

/-- Affine derivative form of an AND gate for a fixed input toggle pattern. -/
def g0BandDeriv (a b : Wire) (da db : Bool) : G0Fact :=
  ((if db then bitOfWire a else 0#768) ^^^
   (if da then bitOfWire b else 0#768),
   da && db)

theorem g0_wireParity_ite_bit (v : Valuation) (a : Wire) (b : Bool) :
    wireParity v (if b then bitOfWire a else 0#768) = (b && v a) := by
  cases b <;> simp [wireParity_bitOfWire, wireParity_zero]

theorem g0_maj_deriv_bool (a b c da db dc : Bool) :
    (maj3 (a ^^ da) (b ^^ db) (c ^^ dc) ^^ maj3 a b c) =
      ((((db ^^ dc) && a) ^^ ((da ^^ dc) && b) ^^ ((da ^^ db) && c)) ^^
       ((da && db) ^^ (da && dc) ^^ (db && dc))) := by
  cases a <;> cases b <;> cases c <;> cases da <;> cases db <;> cases dc <;> decide

theorem g0_band_deriv_bool (a b da db : Bool) :
    (((a ^^ da) && (b ^^ db)) ^^ (a && b)) =
      ((db && a) ^^ (da && b) ^^ (da && db)) := by
  cases a <;> cases b <;> cases da <;> cases db <;> decide

theorem g0MajDeriv_wireParity (v : Valuation) (a b c : Wire) (da db dc : Bool) :
    wireParity v (g0MajDeriv a b c da db dc).1 =
      (((db ^^ dc) && v a) ^^ ((da ^^ dc) && v b) ^^ ((da ^^ db) && v c)) := by
  simp only [g0MajDeriv, wireParity_xor, g0_wireParity_ite_bit]

theorem g0BandDeriv_wireParity (v : Valuation) (a b : Wire) (da db : Bool) :
    wireParity v (g0BandDeriv a b da db).1 =
      ((db && v a) ^^ (da && v b)) := by
  simp only [g0BandDeriv, wireParity_xor, g0_wireParity_ite_bit]

theorem g0MajDeriv_sem (v : Valuation) (a b c : Wire) (da db dc : Bool) :
    (maj3 (v a ^^ da) (v b ^^ db) (v c ^^ dc) ^^ maj3 (v a) (v b) (v c)) =
      (wireParity v (g0MajDeriv a b c da db dc).1 ^^
        (g0MajDeriv a b c da db dc).2) := by
  rw [g0MajDeriv_wireParity]
  have h := g0_maj_deriv_bool (v a) (v b) (v c) da db dc
  simpa [g0MajDeriv] using h

theorem g0BandDeriv_sem (v : Valuation) (a b : Wire) (da db : Bool) :
    (((v a ^^ da) && (v b ^^ db)) ^^ (v a && v b)) =
      (wireParity v (g0BandDeriv a b da db).1 ^^ (g0BandDeriv a b da db).2) := by
  rw [g0BandDeriv_wireParity]
  have h := g0_band_deriv_bool (v a) (v b) da db
  simpa [g0BandDeriv] using h

/-! ## Gate-level checker -/

/-- One gate's candidate-difference check.  Linear gates need only the constant
XOR toggle check; majority/AND gates need a span certificate for the affine
derivative condition. -/
def g0DeltaOK (facts : List G0Fact) (K : Nat) (b63 : Bool)
    (g : Gate) (sup : List Nat) : Bool :=
  let d := g0Delta K b63
  match g.op with
  | .xor xs => (xs.foldl (fun z w => z ^^ d w) false) == d g.lhs
  | .copy x => d x == d g.lhs
  | .maj a b c =>
      let t := g0MajDeriv a b c (d a) (d b) (d c)
      g0SupOK facts sup t.1 (t.2 ^^ d g.lhs)
  | .band a b =>
      let t := g0BandDeriv a b (d a) (d b)
      g0SupOK facts sup t.1 (t.2 ^^ d g.lhs)

/-- The linear-gate part of the candidate check (all gates `CutsetCircuit`). -/
def g0LinGateDeltaOK (K : Nat) (b63 : Bool) (g : Gate) : Bool :=
  match g.op with
  | .xor _ => g0DeltaOK (g0LinearFacts) K b63 g []
  | .copy _ => g0DeltaOK (g0LinearFacts) K b63 g []
  | _ => true

/-- The nonlinear gates in `CutsetCircuit` order (216 entries). -/
def g0NonlinearGates : List Gate :=
  CutsetCircuit.filter (fun g =>
    match g.op with
    | .maj _ _ _ => true
    | .band _ _ => true
    | _ => false)

/-- Pin and output toggle conditions. -/
def g0IOOK (K : Nat) (b63 : Bool) : Bool :=
  guessPins.all (fun p => g0Delta K b63 p.wire == (atom 0).getLsbD p.bit.val) &&
  (List.finRange 64).all (fun i =>
    (!g0Delta K b63 (wire .S1_out i)) && (!g0Delta K b63 (wire .S2_out i)))

/-- One carry-ripple branch: index `K`, boundary toggle flag, hypotheses and the
per-nonlinear-gate GF(2) supports. -/
structure G0Branch where
  K : Nat
  b63 : Bool
  hyps : List G0Fact
  supports : List (List Nat)

/-- Kernel-checkable validity of a ripple branch. -/
def g0BranchOK (br : G0Branch) : Bool :=
  let facts := g0LinearFacts ++ br.hyps
  CutsetCircuit.all (g0LinGateDeltaOK br.K br.b63) &&
  (br.supports.length == g0NonlinearGates.length) &&
  (List.range g0NonlinearGates.length).all (fun i =>
    match g0NonlinearGates[i]?, br.supports[i]? with
    | some g, some sup => g0DeltaOK facts br.K br.b63 g sup
    | _, _ => false) &&
  g0IOOK br.K br.b63

/-! ## Semantic soundness of a branch -/

theorem g0_bne_eq_xor (a b : Bool) : (a != b) = (a ^^ b) := by
  cases a <;> cases b <;> rfl

theorem g0_foldl_xor_delta (f : Wire → Bool) (xs : List Wire) :
    xs.foldl (fun z w => z ^^ f w) false = XSinV.GF2.xorFold f xs := by
  rw [XSinV.GF2.foldl_xor]
  simp [XSinV.GF2.xorFold]

theorem g0_foldl_ne_xor (f : Wire → Bool) (xs : List Wire) (z : Bool) :
    xs.foldl (fun z w => z != f w) z = xs.foldl (fun z w => z ^^ f w) z := by
  induction xs generalizing z with
  | nil => rfl
  | cons a as ih =>
      have h := ih (z ^^ f a)
      simpa [List.foldl_cons, g0_bne_eq_xor] using h

/-- A gate check plus the linear facts implies the candidate valuation
`v ^ δ` satisfies this gate equation when `v` does. -/
theorem g0_xor_cancel (x y : Bool) : ((y ^^ x) ^^ y) = x := by
  cases x <;> cases y <;> decide

theorem g0_xor_swap (x y : Bool) : x = (y ^^ (x ^^ y)) := by
  cases x <;> cases y <;> decide

theorem g0_xor_cancel_left (x y : Bool) : ((x ^^ y) ^^ y) = x := by
  cases x <;> cases y <;> decide

theorem g0DeltaOK_sem (v : Valuation) (facts : List G0Fact)
    (hfacts : ∀ f ∈ facts, wireParity v f.1 = f.2)
    (K : Nat) (b63 : Bool) (g : Gate) (sup : List Nat)
    (hOK : g0DeltaOK facts K b63 g sup = true)
    (hbase : v g.lhs = g.op.eval v) :
    g.op.eval (fun x => v x ^^ g0Delta K b63 x) =
      (v g.lhs ^^ g0Delta K b63 g.lhs) := by
  have hrows : ∀ j (hj : j < facts.length) (_ : j ∈ sup),
      wireParity v (facts[j].1) = facts[j].2 := by
    intro j hj _
    exact hfacts facts[j] (List.mem_iff_getElem.mpr ⟨j, hj, rfl⟩)
  rcases g with ⟨lhs, op⟩
  cases op with
  | xor xs =>
      simp only [g0DeltaOK, GateOp.eval, beq_iff_eq] at hbase hOK ⊢
      have hfoldD : XSinV.GF2.xorFold (fun w => g0Delta K b63 w) xs = g0Delta K b63 lhs := by
        rw [← g0_foldl_xor_delta]
        exact hOK
      have hfoldV : v lhs = XSinV.GF2.xorFold (fun w => v w) xs := by
        rw [← g0_foldl_xor_delta, ← g0_foldl_ne_xor]
        exact hbase
      rw [g0_foldl_ne_xor, g0_foldl_xor_delta, XSinV.GF2.xorFold_xor, hfoldD, ← hfoldV]
  | copy x =>
      simp only [g0DeltaOK, GateOp.eval, beq_iff_eq] at hbase hOK ⊢
      rw [hOK, hbase]
  | maj a b c =>
      simp only [g0DeltaOK, GateOp.eval] at hbase hOK ⊢
      have hsup : wireParity v (g0MajDeriv a b c (g0Delta K b63 a) (g0Delta K b63 b) (g0Delta K b63 c)).1 =
          ((g0MajDeriv a b c (g0Delta K b63 a) (g0Delta K b63 b) (g0Delta K b63 c)).2 ^^
            g0Delta K b63 lhs) :=
        g0SupOK_sound v facts sup _ _ hOK hrows
      have hmaj := g0MajDeriv_sem v a b c
        (g0Delta K b63 a) (g0Delta K b63 b) (g0Delta K b63 c)
      let newm := maj3 (v a ^^ g0Delta K b63 a) (v b ^^ g0Delta K b63 b)
        (v c ^^ g0Delta K b63 c)
      let oldm := maj3 (v a) (v b) (v c)
      let tt := g0MajDeriv a b c (g0Delta K b63 a) (g0Delta K b63 b) (g0Delta K b63 c)
      let dd := g0Delta K b63 lhs
      have h1 : (newm ^^ oldm) = dd := by
        have hh : (newm ^^ oldm) = ((tt.2 ^^ dd) ^^ tt.2) :=
          hmaj.trans (congrArg (fun z => z ^^ tt.2) hsup)
        exact hh.trans (g0_xor_cancel dd tt.2)
      have h3 : newm = (oldm ^^ dd) := by
        have h4 : newm = ((newm ^^ oldm) ^^ oldm) := (g0_xor_cancel_left newm oldm).symm
        have h5 : ((newm ^^ oldm) ^^ oldm) = (dd ^^ oldm) :=
          congrArg (fun z => z ^^ oldm) h1
        have h6 : (dd ^^ oldm) = (oldm ^^ dd) := Bool.xor_comm dd oldm
        exact h4.trans (h5.trans h6)
      exact h3.trans (congrArg (fun z => z ^^ dd) hbase.symm)
  | band a b =>
      simp only [g0DeltaOK, GateOp.eval] at hbase hOK ⊢
      have hsup : wireParity v (g0BandDeriv a b (g0Delta K b63 a) (g0Delta K b63 b)).1 =
          ((g0BandDeriv a b (g0Delta K b63 a) (g0Delta K b63 b)).2 ^^
            g0Delta K b63 lhs) :=
        g0SupOK_sound v facts sup _ _ hOK hrows
      have hband := g0BandDeriv_sem v a b (g0Delta K b63 a) (g0Delta K b63 b)
      let newm := ((v a ^^ g0Delta K b63 a) && (v b ^^ g0Delta K b63 b))
      let oldm := (v a && v b)
      let tt := g0BandDeriv a b (g0Delta K b63 a) (g0Delta K b63 b)
      let dd := g0Delta K b63 lhs
      have h1 : (newm ^^ oldm) = dd := by
        have hh : (newm ^^ oldm) = ((tt.2 ^^ dd) ^^ tt.2) :=
          hband.trans (congrArg (fun z => z ^^ tt.2) hsup)
        exact hh.trans (g0_xor_cancel dd tt.2)
      have h3 : newm = (oldm ^^ dd) := by
        have h4 : newm = ((newm ^^ oldm) ^^ oldm) := (g0_xor_cancel_left newm oldm).symm
        have h5 : ((newm ^^ oldm) ^^ oldm) = (dd ^^ oldm) :=
          congrArg (fun z => z ^^ oldm) h1
        have h6 : (dd ^^ oldm) = (oldm ^^ dd) := Bool.xor_comm dd oldm
        exact h4.trans (h5.trans h6)
      exact h3.trans (congrArg (fun z => z ^^ dd) hbase.symm)

end XSinV.Opt.KActivityKernel
