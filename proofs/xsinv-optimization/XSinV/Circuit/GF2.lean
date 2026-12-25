import XSinV.Circuit.M1
import XSinV.GF2

/-!
# GF(2) rows and gate equations for `CutsetCircuit`

`wireVar v` turns a 768-wire Boolean valuation into a `Nat → Bool` assignment
for `XSinV.GF2.parity`.  `wireParity v row` evaluates a `BitVec 768` row of
wire coefficients.

The keyword of this file is `linearRow?`: a gate with an `.xor` or `.copy` op
has a linear equation and therefore a GF(2) row (lhs plus the RHS occurrence
parity); `maj` and `band` gates are nonlinear and return `none`.

`wireParity_linearRow_of_sat` proves that a satisfied linear gate has parity
zero on its row.  `checkGates_sound` is the resulting soundness theorem for
the gate-index certificate checker.  Only kernel proofs are used; this module
imports the existing `M1` module but none of its `bv_decide` theorems enter
any proof term here.
-/

namespace XSinV

/-- Decode the `WireGroup` of a wire index in `0..767`. -/
def groupOfIndex : Nat → WireGroup
  | 0 => .S1_lo
  | 1 => .S1_hi
  | 2 => .S1_ca
  | 3 => .S1_is
  | 4 => .S1_cb
  | 5 => .S1_out
  | 6 => .S2_lo
  | 7 => .S2_hi
  | 8 => .S2_ca
  | 9 => .S2_is
  | 10 => .S2_cb
  | _ => .S2_out

/-- Inverse decoding of `wireIndex` on valid indices. -/
def wireOfIndex (i : Fin 768) : Wire :=
  (groupOfIndex (i.val / 64), ⟨i.val % 64, Nat.mod_lt _ (by decide)⟩)

theorem groupIndex_groupOfIndex {q : Nat} (h : q < 12) :
    groupIndex (groupOfIndex q) = q := by
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨
      q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 := by omega
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem wireIndex_wireOfIndex (i : Fin 768) : wireIndex (wireOfIndex i) = i.val := by
  unfold wireIndex wireOfIndex
  dsimp only
  have hdiv : i.val / 64 < 12 := by
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_comm]
    exact i.isLt
  rw [groupIndex_groupOfIndex hdiv]
  have h := Nat.div_add_mod i.val 64
  omega

theorem wireOfIndex_wireIndex (w : Wire) :
    wireOfIndex ⟨wireIndex w, wireIndex_lt w⟩ = w := by
  apply wireIndex_inj
  exact wireIndex_wireOfIndex ⟨wireIndex w, wireIndex_lt w⟩

/-- Boolean value of wire variable `i` under a valuation (false out of range). -/
def wireVar (val : Valuation) : Nat → Bool :=
  fun i => if h : i < 768 then val (wireOfIndex ⟨i, h⟩) else false

theorem wireVar_wireIndex (val : Valuation) (w : Wire) :
    wireVar val (wireIndex w) = val w := by
  unfold wireVar
  rw [dite_eq_left (wireIndex_lt w), wireOfIndex_wireIndex]

/-- GF(2) parity of a 768-wire row under a valuation. -/
def wireParity (val : Valuation) (m : BitVec 768) : Bool :=
  GF2.parity (wireVar val) m

theorem wireParity_zero (val : Valuation) : wireParity val 0#768 = false :=
  GF2.parity_zero (wireVar val)

theorem wireParity_xor (val : Valuation) (m₁ m₂ : BitVec 768) :
    wireParity val (m₁ ^^^ m₂) = (wireParity val m₁ ^^ wireParity val m₂) :=
  GF2.parity_xor (wireVar val) m₁ m₂

theorem wireParity_bitOfWire (val : Valuation) (w : Wire) :
    wireParity val (bitOfWire w) = val w := by
  unfold wireParity
  have h := GF2.parity_bit (wireVar val) ⟨wireIndex w, wireIndex_lt w⟩
  rw [wireVar_wireIndex] at h
  simpa [bitOfWire] using h

theorem wireParity_foldl_bits (val : Valuation) (l : List Wire) (m : BitVec 768) :
    wireParity val (l.foldl (fun m w => m ^^^ bitOfWire w) m) =
      (wireParity val m ^^ l.foldl (fun z w => z ^^ val w) false) := by
  induction l generalizing m with
  | nil => simp
  | cons a as ih =>
      rw [List.foldl_cons, ih (m ^^^ bitOfWire a), wireParity_xor, wireParity_bitOfWire]
      simp only [List.foldl_cons, Bool.false_xor]
      rw [Bool.xor_assoc]
      have hacc := GF2.foldl_xor (fun w : Wire => val w) as (val a)
      rw [hacc]
      rfl

theorem wireParity_bitsRow (val : Valuation) (l : List Wire) :
    wireParity val (l.foldl (fun m w => m ^^^ bitOfWire w) 0#768) =
      l.foldl (fun z w => z ^^ val w) false := by
  rw [wireParity_foldl_bits, wireParity_zero]
  simp

/-- The GF(2) row of a linear gate (`none` for `maj`/`band`). -/
def linearRow? (g : Gate) : Option (BitVec 768) :=
  match g.op with
  | .xor xs => some (bitOfWire g.lhs ^^^ xs.foldl (fun m w => m ^^^ bitOfWire w) 0#768)
  | .copy x => some (bitOfWire g.lhs ^^^ bitOfWire x)
  | .maj _ _ _ => none
  | .band _ _ => none

/-- A satisfied linear gate has row parity zero. -/
theorem wireParity_linearRow_of_sat {val : Valuation} {g : Gate} {row : BitVec 768}
    (hsat : val g.lhs = g.op.eval val) (hrow : linearRow? g = some row) :
    wireParity val row = false := by
  rcases g with ⟨lhs, op⟩
  cases op with
  | xor xs =>
      simp only [linearRow?, Option.some.injEq] at hrow
      subst hrow
      simp only [GateOp.eval] at hsat
      rw [wireParity_xor, wireParity_bitOfWire, wireParity_bitsRow]
      rw [← hsat]
      exact Bool.xor_self _
  | copy x =>
      simp only [linearRow?, Option.some.injEq] at hrow
      subst hrow
      simp only [GateOp.eval] at hsat
      rw [wireParity_xor, wireParity_bitOfWire, wireParity_bitOfWire, hsat]
      exact Bool.xor_self _
  | maj x y z => simp [linearRow?] at hrow
  | band x y => simp [linearRow?] at hrow

/-- XOR the linear rows of the gate list entries selected by `idxs`. -/
def xorSelectedGates (gates : List Gate) : List Nat → Option (BitVec 768)
  | [] => some 0#768
  | i :: is =>
      match gates[i]? with
      | none => none
      | some g =>
          match linearRow? g with
          | none => none
          | some r =>
              match xorSelectedGates gates is with
              | none => none
              | some rest => some (r ^^^ rest)

/-- Gate-index linear-combination certificate checker. -/
def checkGates (gates : List Gate) (target : BitVec 768) (idxs : List Nat) : Bool :=
  match xorSelectedGates gates idxs with
  | none => false
  | some r => r == target

theorem checkGates_eq_true_iff (gates : List Gate) (target : BitVec 768) (idxs : List Nat) :
    checkGates gates target idxs = true ↔ xorSelectedGates gates idxs = some target := by
  unfold checkGates
  cases xorSelectedGates gates idxs <;> simp

theorem wireParity_xorSelectedGates {gates : List Gate} {val : Valuation}
    {idxs : List Nat} {acc : BitVec 768}
    (h : xorSelectedGates gates idxs = some acc)
    (hrows : ∀ i g r, gates[i]? = some g → linearRow? g = some r → i ∈ idxs →
      wireParity val r = false) :
    wireParity val acc = false := by
  induction idxs generalizing acc with
  | nil =>
      simp only [xorSelectedGates, Option.some.injEq] at h
      rw [← h, wireParity_zero]
  | cons i is ih =>
      unfold xorSelectedGates at h
      cases hg : gates[i]? with
      | none => simp [hg] at h
      | some g =>
          cases hr : linearRow? g with
          | none => simp [hg, hr] at h
          | some r =>
              cases hs : xorSelectedGates gates is with
              | none => simp [hg, hr, hs] at h
              | some rest =>
                  simp only [hg, hr, hs, Option.some.injEq] at h
                  subst h
                  rw [wireParity_xor, hrows i g r hg hr (by simp), Bool.false_xor]
                  exact ih hs (fun j g' r' hgj hrj hmem =>
                    hrows j g' r' hgj hrj (by simp [hmem]))

/-- Soundness of the gate-index checker: if every selected linear gate equation
holds at `val`, the target row has parity zero. -/
theorem checkGates_sound {gates : List Gate} {val : Valuation} {target : BitVec 768}
    {idxs : List Nat}
    (hc : checkGates gates target idxs = true)
    (hrows : ∀ i g r, gates[i]? = some g → linearRow? g = some r → i ∈ idxs →
      wireParity val r = false) :
    wireParity val target = false := by
  rw [checkGates_eq_true_iff] at hc
  exact wireParity_xorSelectedGates hc hrows

end XSinV
