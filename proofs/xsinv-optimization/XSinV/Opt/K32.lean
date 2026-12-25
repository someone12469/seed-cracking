import XSinV.Spec

/-!
# Abstract K32 refinement lemmas

This file isolates two source-level rewrites in the production K32 kernel:

* the compile-time lane-mask / vector bit-select setup (replacing the runtime
  `{lmask, ~lmask}` table), and
* the necessary-condition early return after out2 bits 0..31.

These are mathematical statements about a lane-word abstraction.  They do not
model the 600-gate data flow, the AVX-512 instructions, the C++ compiler or the
OpenMP scheduler.  No `bv_decide`, `native_decide` or axiom is used.
-/

namespace XSinV.Opt

/-- Little-endian Boolean vector to a 40-bit word. -/
def wordOfBits40 (f : Fin 40 → Bool) : W40 :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (by rw [List.length_ofFn])

theorem wordOfBits40_getLsbD (f : Fin 40 → Bool) (i : Nat) (hi : i < 40) :
    (wordOfBits40 f).getLsbD i = f ⟨i, hi⟩ := by
  unfold wordOfBits40
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hi]

/-- Bit `i` of the offset for lane `k`, computed from the nine basis words. -/
def laneOffsetBit (basis : Fin 9 → W40) (k : Fin 512) (i : Fin 40) : Bool :=
  (List.finRange 9).foldl
    (fun acc j => acc ^^ (Nat.testBit k.val j.val && (basis j).getLsbD i.val))
    false

/-- The 40-bit guess offset of lane `k`. -/
def laneOffset (basis : Fin 9 → W40) (k : Fin 512) : W40 :=
  wordOfBits40 (fun i => laneOffsetBit basis k i)

/-- A broadcast base bit XORed with the lane's constant table bit.  This is the
Boolean value of the K32 vector bit-select + compile-time lane-mask setup. -/
def setupBit (gbase : W40) (basis : Fin 9 → W40) (k : Fin 512) (i : Fin 40) : Bool :=
  gbase.getLsbD i.val ^^ laneOffsetBit basis k i

/-- The K32 setup bit equals bit `i` of `gbase xor laneOffset basis k`. -/
theorem setupBit_eq_laneGuess (gbase : W40) (basis : Fin 9 → W40)
    (k : Fin 512) (i : Fin 40) :
    setupBit gbase basis k i = (gbase ^^^ laneOffset basis k).getLsbD i.val := by
  unfold setupBit laneOffset
  rw [BitVec.getLsbD_xor]
  rw [wordOfBits40_getLsbD (fun j => laneOffsetBit basis k j) i.val i.isLt]

/-- The nine lane-basis words in the production K32 tables. -/
def KLaneBasisList : List W40 :=
  [1#40, 2#40, 0x10000004#40, 8#40, 16#40, 32#40, 64#40, 128#40, 256#40]

def KLaneBasis (j : Fin 9) : W40 :=
  KLaneBasisList.getD j.val 0#40

/-- No single basis word has a bit in the non-special positions. -/
theorem KLaneBasis_getLsbD_false_of_not_special :
    ∀ (i : Fin 40) (j : Fin 9), 9 ≤ i.val → i.val ≠ 28 →
      (KLaneBasis j).getLsbD i.val = false := by
  decide

theorem laneOffsetBit_false_of_basis_false (basis : Fin 9 → W40)
    (k : Fin 512) (i : Fin 40)
    (h : ∀ j : Fin 9, (basis j).getLsbD i.val = false) :
    laneOffsetBit basis k i = false := by
  unfold laneOffsetBit
  have aux : ∀ l : List (Fin 9),
      l.foldl (fun acc j => acc ^^
        (Nat.testBit k.val j.val && (basis j).getLsbD i.val)) false = false := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
        have ha : (Nat.testBit k.val a.val &&
            (basis a).getLsbD i.val) = false := by
          rw [h a]
          cases Nat.testBit k.val a.val <;> rfl
        rw [List.foldl_cons, ha, Bool.false_xor]
        exact ih
  exact aux (List.finRange 9)

/-- For the K/VM lane basis every non-special bit mask is identically zero.
This is the finite fact that justifies the K32 shortcut branch which emits a
broadcast bit without loading a lane mask. -/
theorem KLaneBasis_laneOffsetBit_false_of_not_special :
    ∀ (i : Fin 40), 9 ≤ i.val → i.val ≠ 28 → ∀ k : Fin 512,
      laneOffsetBit KLaneBasis k i = false := by
  intro i hge hne k
  exact laneOffsetBit_false_of_basis_false KLaneBasis k i
    (fun j => KLaneBasis_getLsbD_false_of_not_special i j hge hne)

theorem KLaneBasis_laneOffsetBit_false (i : Fin 40)
    (hge : 9 ≤ i.val) (hne : i.val ≠ 28) (k : Fin 512) :
    laneOffsetBit KLaneBasis k i = false :=
  KLaneBasis_laneOffsetBit_false_of_not_special i hge hne k

/-- `bitMatch i k` records equality of bit `i` of lane `k`'s computed word and
the target word.  `survives bitMatch n k` is the lane bit in `alive2` after the
first `n` bits. -/
def survives {L : Nat} (bitMatch : Nat → Fin L → Bool) (n : Nat) (k : Fin L) : Bool :=
  decide (∀ i : Fin n, bitMatch i.val k = true)

theorem survives_mono {L : Nat} {bitMatch : Nat → Fin L → Bool}
    {n m : Nat} (hnm : n ≤ m) {k : Fin L}
    (h : survives bitMatch m k = true) : survives bitMatch n k = true := by
  unfold survives at h ⊢
  rw [decide_eq_true_eq] at h ⊢
  intro i
  exact h ⟨i.val, Nat.lt_of_lt_of_le i.isLt hnm⟩

/-- `anyLane mask` is the source's OR-reduction of a lane bit-mask to a Bool. -/
def anyLane {L : Nat} (mask : Fin L → Bool) : Bool :=
  decide (∃ k : Fin L, mask k = true)

theorem anyLane_mono {L : Nat} {f g : Fin L → Bool}
    (h : ∀ k, f k = true → g k = true) (hf : anyLane f = true) :
    anyLane g = true := by
  unfold anyLane at hf ⊢
  rw [decide_eq_true_eq] at hf ⊢
  obtain ⟨k, hk⟩ := hf
  exact ⟨k, h k hk⟩

theorem anyLane_survives_mono {L : Nat} {bitMatch : Nat → Fin L → Bool}
    {n m : Nat} (hnm : n ≤ m) :
    anyLane (survives bitMatch m) = true →
      anyLane (survives bitMatch n) = true := by
  intro h
  exact anyLane_mono (fun k hk => survives_mono hnm hk) h

/-- If every lane mismatches out2 in bits 0..31, every lane also mismatches
the full 64-bit word.  This is the safety direction of the K32 early return. -/
theorem k32_all_dead_at_32_implies_all_dead_at_64 {L : Nat}
    {bitMatch : Nat → Fin L → Bool}
    (h32 : anyLane (survives bitMatch 32) = false) :
    anyLane (survives bitMatch 64) = false := by
  cases h64 : anyLane (survives bitMatch 64) with
  | false => rfl
  | true =>
      have h32t : anyLane (survives bitMatch 32) = true :=
        anyLane_survives_mono (L := L) (bitMatch := bitMatch)
          (by decide) h64
      rw [h32] at h32t
      cases h32t

/-- Outcome of the K32 control flow, where the full 64-bit predicate is the
reference result and a zero lane mask at bit 32 returns false immediately. -/
def k32Result {L : Nat} (bitMatch : Nat → Fin L → Bool) : Bool :=
  if anyLane (survives bitMatch 32) then anyLane (survives bitMatch 64) else false

/-- K32's control flow returns exactly the old full 64-bit predicate. -/
theorem k32Result_eq_full {L : Nat} (bitMatch : Nat → Fin L → Bool) :
    k32Result bitMatch = anyLane (survives bitMatch 64) := by
  unfold k32Result
  cases h32 : anyLane (survives bitMatch 32) with
  | true => simp
  | false =>
      have h64f : anyLane (survives bitMatch 64) = false :=
        k32_all_dead_at_32_implies_all_dead_at_64 h32
      simp [h64f]

/-- Word-level corollary: every full 64-bit match has a lane that matches the
low 32 bits. -/
theorem word_low32_survivor_of_full64 {L : Nat} (w : Fin L → W64) (target : W64)
    (h : ∃ k : Fin L, ∀ i : Fin 64,
      (w k).getLsbD i.val = target.getLsbD i.val) :
    ∃ k : Fin L, ∀ i : Fin 32,
      (w k).getLsbD i.val = target.getLsbD i.val := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, fun i => hk ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩⟩

end XSinV.Opt
