import XSinV.Circuit.GF2
import XSinV.Circuit.S2CertData
import XSinV.Circuit.S2Law
import XSinV.Enum.M1Reference

/-!
# Kernel-only S2-step law via GF(2) row certificates

This module proves `S2_eq_step_holds_kernel : S2_eq_step` without `bv_decide`,
`native_decide`, or any native-evaluator axiom.  The proof has three layers:

1. `s2LoRow i` / `s2HiRow i` are the GF(2) rows of the two `Step` word equations
   at bit `i` (the `S2` target wire plus the rotated/XOR term wires).  The
   lemmas `loRow_parity_iff` and `hiRow_parity_iff` show that zero row parity is
   exactly the corresponding `getLsbD` equality of the `Step` formula.
2. `s2LoCheck i` / `s2HiCheck i` are kernel `decide` facts: for each of the 128
   targets, the gate indices from the existing JSON certificate select linear
   gate rows whose XOR is the target row.  `checkGates_sound` converts the
   pointwise gate equations into zero parity of every target row.
3. `BitVec.eq_of_getLsbD_eq` lifts the 128 bit equalities to the two word
   equalities, and `S2_eq_step_holds_kernel` is assembled as before.

No JSON helper text is trusted; the Lean checker recomputes each selected gate
row from `CutsetCircuit` and validates the XOR identity itself.
-/

namespace XSinV

/-- Index `i + k` modulo 64 (little-endian bit rotation index). -/
def rotIdx (i : Fin 64) (k : Nat) : Fin 64 :=
  ⟨(i.val + k) % 64, Nat.mod_lt _ (by decide)⟩

/-- Target GF(2) row for bit `i` of the `S2_lo` equation. -/
def s2LoRow (i : Fin 64) : BitVec 768 :=
  (((bitOfWire (.S2_lo, i) ^^^ bitOfWire (.S1_lo, rotIdx i 15)) ^^^
      bitOfWire (.S1_lo, i)) ^^^ bitOfWire (.S1_hi, i)) ^^^
    (if h : 21 ≤ i.val then
      (bitOfWire (.S1_lo, ⟨i.val - 21, by omega⟩) ^^^
       bitOfWire (.S1_hi, ⟨i.val - 21, by omega⟩))
     else 0#768)

/-- Target GF(2) row for bit `i` of the `S2_hi` equation. -/
def s2HiRow (i : Fin 64) : BitVec 768 :=
  (bitOfWire (.S2_hi, i) ^^^ bitOfWire (.S1_lo, rotIdx i 36)) ^^^
    bitOfWire (.S1_hi, rotIdx i 36)

theorem wireWord_getLsbD (val : Valuation) (grp : WireGroup) (i : Fin 64) :
    (wireWord val grp).getLsbD i.val = val (grp, i) := by
  unfold wireWord
  have h := wordOfBits_getLsbD (fun j : Fin 64 => val (grp, j)) i.val i.isLt
  simpa using h

theorem wireWord_getLsbD_nat (val : Valuation) (grp : WireGroup) (j : Nat) (hj : j < 64) :
    (wireWord val grp).getLsbD j = val (grp, ⟨j, hj⟩) := by
  simpa using wireWord_getLsbD val grp ⟨j, hj⟩

/-- Parity expansion of the low-word target row. -/
theorem wireParity_s2LoRow (val : Valuation) (i : Fin 64) :
    wireParity val (s2LoRow i) =
      (val (.S2_lo, i) ^^ val (.S1_lo, rotIdx i 15) ^^ val (.S1_lo, i) ^^
        val (.S1_hi, i) ^^
        if h : 21 ≤ i.val then
          (val (.S1_lo, ⟨i.val - 21, by omega⟩) ^^ val (.S1_hi, ⟨i.val - 21, by omega⟩))
        else false) := by
  unfold s2LoRow
  by_cases h : 21 ≤ i.val
  · simp [h, wireParity_xor, wireParity_bitOfWire]
  · simp [h, wireParity_xor, wireParity_bitOfWire]

/-- Parity expansion of the high-word target row. -/
theorem wireParity_s2HiRow (val : Valuation) (i : Fin 64) :
    wireParity val (s2HiRow i) =
      (val (.S2_hi, i) ^^ val (.S1_lo, rotIdx i 36) ^^ val (.S1_hi, rotIdx i 36)) := by
  unfold s2HiRow
  simp [wireParity_xor, wireParity_bitOfWire]

-- Bit-level lemmas for the `Step` word formula.

theorem getLsbD_rotl49 (x : W64) (i : Fin 64) :
    (rotl x 49).getLsbD i.val = x.getLsbD ((i.val + 15) % 64) := by
  rw [rotl, BitVec.getLsbD_rotateLeft]
  have hi := i.isLt
  by_cases h : i.val < 49
  · rw [ite_eq_left h]
    congr 1
    omega
  · rw [ite_eq_right h]
    simp only [hi, decide_true, Bool.true_and]
    congr 1
    omega

theorem getLsbD_rotl28 (x : W64) (i : Fin 64) :
    (rotl x 28).getLsbD i.val = x.getLsbD ((i.val + 36) % 64) := by
  rw [rotl, BitVec.getLsbD_rotateLeft]
  have hi := i.isLt
  by_cases h : i.val < 28
  · rw [ite_eq_left h]
    congr 1
    omega
  · rw [ite_eq_right h]
    simp only [hi, decide_true, Bool.true_and]
    congr 1
    omega

theorem getLsbD_shiftLeft21 (x : W64) (i : Fin 64) :
    (x <<< 21).getLsbD i.val = if i.val < 21 then false else x.getLsbD (i.val - 21) := by
  rw [BitVec.getLsbD_shiftLeft]
  simp only [i.isLt, decide_true, Bool.true_and]
  by_cases h : i.val < 21 <;> simp [h]

theorem getLsbD_rotl49_wire (val : Valuation) (i : Fin 64) :
    (rotl (wireWord val .S1_lo) 49).getLsbD i.val = val (.S1_lo, rotIdx i 15) := by
  rw [getLsbD_rotl49]
  rw [wireWord_getLsbD_nat val .S1_lo ((i.val + 15) % 64) (Nat.mod_lt _ (by decide))]
  rfl

/-- Bit `i` of the low-word `Step` formula, expanded into `S1` wire bits. -/
theorem loStep_getLsbD (val : Valuation) (i : Fin 64) :
    (rotl (wireWord val .S1_lo) 49 ^^^
        (wireWord val .S1_lo ^^^ wireWord val .S1_hi) ^^^
        ((wireWord val .S1_lo ^^^ wireWord val .S1_hi) <<< 21)).getLsbD i.val =
      (val (.S1_lo, rotIdx i 15) ^^ val (.S1_lo, i) ^^ val (.S1_hi, i) ^^
        if h : 21 ≤ i.val then
          (val (.S1_lo, ⟨i.val - 21, by omega⟩) ^^ val (.S1_hi, ⟨i.val - 21, by omega⟩))
        else false) := by
  simp only [BitVec.getLsbD_xor]
  rw [getLsbD_rotl49_wire, getLsbD_shiftLeft21]
  by_cases h : i.val < 21
  · rw [ite_eq_left h]
    have hge : ¬ 21 ≤ i.val := by omega
    rw [dite_eq_right hge]
    simp only [wireWord_getLsbD]
    cases val (.S1_lo, rotIdx i 15) <;> cases val (.S1_lo, i) <;>
      cases val (.S1_hi, i) <;> rfl
  · rw [ite_eq_right h]
    have hge : 21 ≤ i.val := by omega
    rw [dite_eq_left hge]
    rw [BitVec.getLsbD_xor]
    rw [wireWord_getLsbD_nat val .S1_lo (i.val - 21) (by omega),
        wireWord_getLsbD_nat val .S1_hi (i.val - 21) (by omega)]
    simp only [wireWord_getLsbD]
    cases val (.S1_lo, rotIdx i 15) <;> cases val (.S1_lo, i) <;>
      cases val (.S1_hi, i) <;>
      cases val (.S1_lo, ⟨i.val - 21, by omega⟩) <;>
      cases val (.S1_hi, ⟨i.val - 21, by omega⟩) <;> rfl

/-- Bit `i` of the high-word `Step` formula, expanded into `S1` wire bits. -/
theorem hiStep_getLsbD (val : Valuation) (i : Fin 64) :
    (rotl (wireWord val .S1_lo ^^^ wireWord val .S1_hi) 28).getLsbD i.val =
      (val (.S1_lo, rotIdx i 36) ^^ val (.S1_hi, rotIdx i 36)) := by
  rw [getLsbD_rotl28]
  rw [BitVec.getLsbD_xor]
  rw [wireWord_getLsbD_nat val .S1_lo ((i.val + 36) % 64) (Nat.mod_lt _ (by decide)),
      wireWord_getLsbD_nat val .S1_hi ((i.val + 36) % 64) (Nat.mod_lt _ (by decide))]
  rfl

private theorem xor3_eq_false_iff (a b c : Bool) :
    ((a ^^ b) ^^ c) = false ↔ a = (b ^^ c) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem xor5_eq_false_iff (a b c d e : Bool) :
    ((((a ^^ b) ^^ c) ^^ d) ^^ e) = false ↔ a = (((b ^^ c) ^^ d) ^^ e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- Zero parity of the low target row is the bit-`i` `S2_lo` equation. -/
theorem loRow_parity_iff (val : Valuation) (i : Fin 64) :
    wireParity val (s2LoRow i) = false ↔
      (wireWord val .S2_lo).getLsbD i.val =
        (rotl (wireWord val .S1_lo) 49 ^^^
          (wireWord val .S1_lo ^^^ wireWord val .S1_hi) ^^^
          ((wireWord val .S1_lo ^^^ wireWord val .S1_hi) <<< 21)).getLsbD i.val := by
  rw [wireParity_s2LoRow, xor5_eq_false_iff, loStep_getLsbD, wireWord_getLsbD]

/-- Zero parity of the high target row is the bit-`i` `S2_hi` equation. -/
theorem hiRow_parity_iff (val : Valuation) (i : Fin 64) :
    wireParity val (s2HiRow i) = false ↔
      (wireWord val .S2_hi).getLsbD i.val =
        (rotl (wireWord val .S1_lo ^^^ wireWord val .S1_hi) 28).getLsbD i.val := by
  rw [wireParity_s2HiRow, xor3_eq_false_iff, hiStep_getLsbD, wireWord_getLsbD]

-- Kernel `decide` validation of the 128 gate-index certificates.

/-- Check all 64 low-word target certificates. -/
def s2LoCertOK : Bool :=
  (List.finRange 64).all fun i =>
    checkGates CutsetCircuit (s2LoRow i) (s2LoGateIdxs.getD i.val [])

/-- Check all 64 high-word target certificates. -/
def s2HiCertOK : Bool :=
  (List.finRange 64).all fun i =>
    checkGates CutsetCircuit (s2HiRow i) (s2HiGateIdxs.getD i.val [])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem s2LoCertOK_true : s2LoCertOK = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem s2HiCertOK_true : s2HiCertOK = true := by decide

theorem s2LoCheck (i : Fin 64) :
    checkGates CutsetCircuit (s2LoRow i) (s2LoGateIdxs.getD i.val []) = true :=
  (List.all_eq_true.mp s2LoCertOK_true) i (List.mem_finRange i)

theorem s2HiCheck (i : Fin 64) :
    checkGates CutsetCircuit (s2HiRow i) (s2HiGateIdxs.getD i.val []) = true :=
  (List.all_eq_true.mp s2HiCertOK_true) i (List.mem_finRange i)

/-- Every valuation satisfying the 600 gate equations has zero parity on all
128 S2 target rows. -/
theorem s2Row_parity_of_satisfies {val : Valuation}
    (hsat : ∀ g ∈ CutsetCircuit, val g.lhs = g.op.eval val) (i : Fin 64) :
    wireParity val (s2LoRow i) = false ∧ wireParity val (s2HiRow i) = false := by
  constructor
  · apply checkGates_sound (s2LoCheck i)
    intro j g r hg hr hmem
    exact wireParity_linearRow_of_sat (hsat g (List.mem_of_getElem? hg)) hr
  · apply checkGates_sound (s2HiCheck i)
    intro j g r hg hr hmem
    exact wireParity_linearRow_of_sat (hsat g (List.mem_of_getElem? hg)) hr

/-- The S2 word-law now follows from the gate equations using only the GF(2)
certificate checker, for an arbitrary 12-word gate valuation. -/
theorem gate_sat_implies_step_words_kernel
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : W64)
    (h : CutsetCircuit.all (fun g =>
      (vOfWords w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 g.lhs ==
        g.op.eval (vOfWords w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11))) = true) :
    ((w6 == (rotl w0 49 ^^^ (w0 ^^^ w1) ^^^ ((w0 ^^^ w1) <<< 21))) &&
      (w7 == rotl (w0 ^^^ w1) 28)) = true := by
  let val := vOfWords w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11
  have hsat : ∀ g ∈ CutsetCircuit, val g.lhs = g.op.eval val := by
    intro g hg
    have := (List.all_eq_true.mp h) g hg
    simpa using this
  have hw0 : wireWord val .S1_lo = w0 := by
    dsimp only [val]
    unfold wireWord vOfWords
    simpa using wordOfBits_of_word w0
  have hw1 : wireWord val .S1_hi = w1 := by
    dsimp only [val]
    unfold wireWord vOfWords
    simpa using wordOfBits_of_word w1
  have hw6 : wireWord val .S2_lo = w6 := by
    dsimp only [val]
    unfold wireWord vOfWords
    simpa using wordOfBits_of_word w6
  have hw7 : wireWord val .S2_hi = w7 := by
    dsimp only [val]
    unfold wireWord vOfWords
    simpa using wordOfBits_of_word w7
  have hlo : w6 = rotl w0 49 ^^^ (w0 ^^^ w1) ^^^ ((w0 ^^^ w1) <<< 21) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hbit := (loRow_parity_iff val ⟨j, hj⟩).mp
      (s2Row_parity_of_satisfies hsat ⟨j, hj⟩).1
    rw [hw6, hw0, hw1] at hbit
    exact hbit
  have hhi : w7 = rotl (w0 ^^^ w1) 28 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hbit := (hiRow_parity_iff val ⟨j, hj⟩).mp
      (s2Row_parity_of_satisfies hsat ⟨j, hj⟩).2
    rw [hw7, hw0, hw1] at hbit
    exact hbit
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  exact ⟨hlo, hhi⟩

/-- **Kernel-only S2-step law**: for arbitrary outputs and guesses the final
circuit valuation satisfies `S2State = Step (S1State)`. -/
theorem S2_eq_step_holds_kernel : S2_eq_step := by
  intro o g
  let v := evalCircuit o g
  let w0 := wireWord v .S1_lo
  let w1 := wireWord v .S1_hi
  let w2 := wireWord v .S1_ca
  let w3 := wireWord v .S1_is
  let w4 := wireWord v .S1_cb
  let w5 := wireWord v .S1_out
  let w6 := wireWord v .S2_lo
  let w7 := wireWord v .S2_hi
  let w8 := wireWord v .S2_ca
  let w9 := wireWord v .S2_is
  let w10 := wireWord v .S2_cb
  let w11 := wireWord v .S2_out
  have hsat := evalCircuit_satisfies o g
  have hv : vOfWords w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 = v := by
    funext w
    rcases w with ⟨grp, i⟩
    have hword : ∀ grp : WireGroup, (wireWord v grp).getLsbD i.val = v (grp, i) := by
      intro grp
      unfold wireWord
      rw [wordOfBits_getLsbD _ i.val i.isLt]
    cases grp <;>
      (simp only [vOfWords, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11];
       exact hword _)
  have hb : CutsetCircuit.all (fun gate =>
      (vOfWords w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 gate.lhs ==
        gate.op.eval (vOfWords w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11))) = true := by
    rw [List.all_eq_true]
    intro gate hg
    have hsg : v gate.lhs = gate.op.eval v := hsat gate hg
    rw [hv, hsg]
    simp
  have hstepBool := gate_sat_implies_step_words_kernel
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 hb
  rw [Bool.and_eq_true] at hstepBool
  rcases hstepBool with ⟨hlo, hhi⟩
  have hlo' : w6 = rotl w0 49 ^^^ (w0 ^^^ w1) ^^^ ((w0 ^^^ w1) <<< 21) := by
    simpa using hlo
  have hhi' : w7 = rotl (w0 ^^^ w1) 28 := by
    simpa using hhi
  have hstep : Step { lo := w0, hi := w1 } = { lo := w6, hi := w7 } := by
    unfold Step
    dsimp only
    rw [← hlo', ← hhi']
  change S2State v = Step (S1State v)
  unfold S2State S1State
  exact hstep.symm

/-- The semantic out2-filter exactness theorem with the S2 law supplied by
`S2_eq_step_holds_kernel`.  Its axiom closure therefore contains only the
separate H1 native-evaluator axiom (and the standard axioms), not the S2
`bv_decide` axiom.  The caveat that `AcceptCircuit` is the ideal semantic
truth-verifier predicate is unchanged from M1. -/
theorem filteredReferenceResults_exact_kernelS2 (o : Output) :
    FilteredReferenceResults o = Preimage o :=
  filteredReferenceResults_exact_unconditional S2_eq_step_holds_kernel o

end XSinV
