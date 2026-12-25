import XSinV.Opt.KCover
import XSinV.Opt.K32
import XSinV.Opt.A2BlockData
import Init.Data.BitVec.Bitblast

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Bit-sliced out2 filter refinement

This module defines a lane-indexed bit-sliced interpretation of the generated
600-gate `CutsetCircuit` and the two ripple-carry additions used by the
optimized K32 out2 filter.  It then proves:

* lane-by-lane agreement of the bit-sliced gate evaluation with `evalCircuit`;
* equality of the word-level out2 computation with `Rnd (S2State ...)`;
* the filter's no-false-negative property (from the independent `S2_eq_step`
  premise, not from a semantic proxy definition);
* instantiation of the abstract K32 early-exit lemma for a 512-lane batch;
* a conditional `K32Results` set-equality theorem whose soundness direction
  contains the exact `AcceptCircuit` verifier.

The module does not add `bv_decide`, `native_decide`, or a new axiom.
-/

namespace XSinV.Opt

open XSinV

/-! ## Lane-indexed bit-sliced evaluation of the generated gate list -/

set_option maxRecDepth 20000 in
/-- The gate list read from the current `a2_gen_block.inc` snapshot is the
already emitted `CutsetCircuit` literal, checked in the Lean kernel. -/
theorem a2Block_eq_cutset : A2Block = CutsetCircuit := rfl

theorem a2GuessPins_eq_guessPins : A2GuessPins = guessPins := rfl

/-- One bit per lane of a 512-lane K32 batch. -/
abbrev LaneVec := Fin 512 → Bool

/-- A bit-sliced value for every node of the generated gate list. -/
abbrev SliceVal := Wire → LaneVec

/-- The guess of lane `k`: XOR the base with the basis offset, not integer add. -/
def laneGuess (gbase : W40) (k : Fin 512) : W40 :=
  gbase ^^^ laneOffset KLaneBasis k

theorem laneGuess_getLsbD_eq_setupBit (gbase : W40) (k : Fin 512) (i : Fin 40) :
    (laneGuess gbase k).getLsbD i.val = setupBit gbase KLaneBasis k i :=
  (setupBit_eq_laneGuess gbase KLaneBasis k i).symm

/-- Initial output-wire planes: broadcast the two target output words. -/
def sliceOutputSeed (o : Output) : SliceVal :=
  fun w _ => outputSeed o w

/-- Set one guessed input plane from the corresponding lane bit of `laneGuess`. -/
def sliceSetPin (v : SliceVal) (p : GuessPin) (gbase : W40) : SliceVal :=
  fun w k =>
    if w = p.wire then (laneGuess gbase k).getLsbD p.bit.val else v w k

/-- The bit-sliced input assignment: 128 output lanes plus 40 guess bit planes. -/
def initialSliceValuation (o : Output) (gbase : W40) : SliceVal :=
  A2GuessPins.foldl (fun v p => sliceSetPin v p gbase) (sliceOutputSeed o)

/-- Apply one generated gate pointwise to all 512 lanes. -/
def applySliceGate (v : SliceVal) (g : Gate) : SliceVal :=
  fun w k => if w = g.lhs then g.op.eval (fun x => v x k) else v w k

/-- Run the 600 generated gates in order, bit-sliced across all lanes. -/
def runSliceGates : List Gate → SliceVal → SliceVal
  | [], v => v
  | g :: gs, v => runSliceGates gs (applySliceGate v g)

/-- The real out2 data path for a batch: same 600 gates, all 512 lanes. -/
def sliceEvalBatch (o : Output) (gbase : W40) : SliceVal :=
  runSliceGates A2Block (initialSliceValuation o gbase)

theorem foldl_sliceSetPin (pins : List GuessPin) (gbase : W40)
    (seedS : SliceVal) (seedB : Valuation) (k : Fin 512)
    (h : ∀ w, seedS w k = seedB w) :
    ∀ w, (pins.foldl (fun v p => sliceSetPin v p gbase) seedS) w k =
      pins.foldl
        (fun v p => setWire v p.wire ((laneGuess gbase k).getLsbD p.bit.val))
        seedB w := by
  induction pins generalizing seedS seedB with
  | nil => exact h
  | cons p ps ih =>
      simp only [List.foldl_cons]
      apply ih
      intro w
      unfold sliceSetPin setWire
      by_cases hw : w = p.wire
      · simp [hw]
      · simp only [hw, if_false]
        exact h w

theorem initialSliceValuation_agree (o : Output) (gbase : W40)
    (k : Fin 512) (w : Wire) :
    initialSliceValuation o gbase w k =
      initialValuation o (laneGuess gbase k) w := by
  unfold initialSliceValuation initialValuation
  rw [a2GuessPins_eq_guessPins]
  apply foldl_sliceSetPin guessPins gbase (sliceOutputSeed o) (outputSeed o) k
  intro w
  rfl

theorem gateOp_eval_congr_lane (op : GateOp) (v : SliceVal) (bv : Valuation)
    (k : Fin 512) (h : ∀ w, v w k = bv w) :
    op.eval (fun w => v w k) = op.eval bv := by
  cases op <;> simp [GateOp.eval, h]

theorem applySliceGate_agree (v : SliceVal) (bv : Valuation) (k : Fin 512)
    (h : ∀ w, v w k = bv w) (g : Gate) (w : Wire) :
    applySliceGate v g w k = g.apply bv w := by
  unfold applySliceGate Gate.apply
  by_cases hw : w = g.lhs
  · subst hw
    simp only [if_pos]
    exact gateOp_eval_congr_lane g.op v bv k h
  · simp only [hw, if_false]
    exact h w

theorem runSliceGates_agree (gates : List Gate) (v : SliceVal) (bv : Valuation)
    (k : Fin 512) (h : ∀ w, v w k = bv w) :
    ∀ w, runSliceGates gates v w k = runGates gates bv w := by
  induction gates generalizing v bv with
  | nil => exact h
  | cons g gs ih =>
      simp only [runSliceGates, runGates_cons]
      apply ih (applySliceGate v g) (g.apply bv)
      intro w
      exact applySliceGate_agree v bv k h g w

/-- Lane `k` of the sliced batch is exactly the scalar circuit at its guess. -/
theorem sliceEvalBatch_agree (o : Output) (gbase : W40)
    (k : Fin 512) (w : Wire) :
    sliceEvalBatch o gbase w k = evalCircuit o (laneGuess gbase k) w := by
  unfold sliceEvalBatch evalCircuit
  rw [a2Block_eq_cutset]
  apply runSliceGates_agree CutsetCircuit (initialSliceValuation o gbase)
    (initialValuation o (laneGuess gbase k)) k
  intro x
  exact initialSliceValuation_agree o gbase k x

/-! ## Word extraction and the two ripple-carry additions -/

/-- Assemble the 64 word bits of one lane from a sliced wire valuation. -/
def sliceWord (v : SliceVal) (grp : WireGroup) (k : Fin 512) : W64 :=
  wordOfBits (fun i => v (grp, i) k)

theorem sliceWord_getLsbD (v : SliceVal) (grp : WireGroup) (k : Fin 512)
    (i : Fin 64) :
    (sliceWord v grp k).getLsbD i.val = v (grp, i) k := by
  unfold sliceWord
  rw [wordOfBits_getLsbD (fun j => v (grp, j) k) i.val i.isLt]

theorem wireWord_getLsbD (v : Valuation) (grp : WireGroup) (i : Fin 64) :
    (wireWord v grp).getLsbD i.val = v (grp, i) := by
  unfold wireWord
  rw [wordOfBits_getLsbD (fun j => v (grp, j)) i.val i.isLt]

theorem sliceWord_sliceEvalBatch (o : Output) (gbase : W40)
    (grp : WireGroup) (k : Fin 512) :
    sliceWord (sliceEvalBatch o gbase) grp k =
      wireWord (evalCircuit o (laneGuess gbase k)) grp := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : (sliceWord (sliceEvalBatch o gbase) grp k).getLsbD i =
      sliceEvalBatch o gbase (grp, ⟨i, hi⟩) k := by
    simpa using sliceWord_getLsbD (sliceEvalBatch o gbase) grp k ⟨i, hi⟩
  have h2 : (wireWord (evalCircuit o (laneGuess gbase k)) grp).getLsbD i =
      evalCircuit o (laneGuess gbase k) (grp, ⟨i, hi⟩) := by
    simpa using wireWord_getLsbD (evalCircuit o (laneGuess gbase k)) grp ⟨i, hi⟩
  rw [h1, h2, sliceEvalBatch_agree]

/-- Rebuild the 128-bit S1 state from the bit-sliced lanes, exactly as
`v_verify_batch_lane` extracts its two 64-bit words. -/
def sliceRecovered (v : SliceVal) (k : Fin 512) : State :=
  { lo := sliceWord v .S1_lo k, hi := sliceWord v .S1_hi k }

theorem sliceRecovered_sliceEvalBatch (o : Output) (gbase : W40) (k : Fin 512) :
    sliceRecovered (sliceEvalBatch o gbase) k = recovered o (laneGuess gbase k) := by
  simp only [sliceRecovered, recovered, sliceWord_sliceEvalBatch]

/-- The carry recurrence exactly as written in `v_batch_out2_lane_table`:
`carry = (a & b) ^ (c & (a ^ b))`. -/
def carryAt (a b : W64) : Nat → Bool
  | 0 => false
  | i + 1 =>
      let x := a.getLsbD i
      let y := b.getLsbD i
      (x && y) ^^ (carryAt a b i && (x ^^ y))

theorem carryStep_eq_atLeastTwo (x y c : Bool) :
    ((x && y) ^^ (c && (x ^^ y))) = Bool.atLeastTwo x y c := by
  cases x <;> cases y <;> cases c <;> rfl

theorem carryAt_eq_bitvecCarry (a b : W64) (i : Nat) :
    carryAt a b i = BitVec.carry i a b false := by
  induction i with
  | zero => simp [carryAt]
  | succ i ih =>
      rw [carryAt, ih, BitVec.carry_succ]
      exact carryStep_eq_atLeastTwo _ _ _

/-- Word-built sum from the source's bit recurrence (carry starts false). -/
def rippleSum (a b : W64) : W64 :=
  wordOfBits (fun i =>
    a.getLsbD i.val ^^ b.getLsbD i.val ^^ carryAt a b i.val)

theorem rippleSum_eq_add (a b : W64) : rippleSum a b = a + b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rippleSum, wordOfBits_getLsbD (fun j =>
      a.getLsbD j.val ^^ b.getLsbD j.val ^^ carryAt a b j.val) i hi]
  rw [BitVec.getLsbD_add hi a b, carryAt_eq_bitvecCarry]
  simp [Bool.xor_assoc]

/-- Bit `i` of `rotl x 17` is `x[(i+47) & 63]`, matching the C++ index. -/
theorem getLsbD_rotl17 (x : W64) (i : Fin 64) :
    (rotl x 17).getLsbD i.val = x.getLsbD ((i.val + 47) &&& 63) := by
  unfold rotl
  rw [BitVec.getLsbD_rotateLeft]
  have hmod : 17 % 64 = 17 := by decide
  have hidx : ∀ j : Nat, j < 64 →
      ((j + 47) &&& 63) = (if j < 17 then 64 - 17 + j else j - 17) := by
    decide
  rw [hmod, hidx i.val i.isLt]
  by_cases h : i.val < 17
  · simp [h]
  · simp [h, i.isLt]

/-- The source's word-level out2 value: `rotl(lo+hi,17) + lo`. -/
def out2WordFrom (lo hi : W64) : W64 :=
  rippleSum (rotl (rippleSum lo hi) 17) lo

/-- The out2 word computed from the S2 wires of an arbitrary-guess circuit run. -/
def out2Word (o : Output) (g : W40) : W64 :=
  out2WordFrom (wireWord (evalCircuit o g) .S2_lo)
    (wireWord (evalCircuit o g) .S2_hi)

/-- The per-lane out2 word computed from the bit-sliced batch registers. -/
def out2SliceWord (v : SliceVal) (k : Fin 512) : W64 :=
  out2WordFrom (sliceWord v .S2_lo k) (sliceWord v .S2_hi k)

theorem out2SliceWord_sliceEvalBatch (o : Output) (gbase : W40) (k : Fin 512) :
    out2SliceWord (sliceEvalBatch o gbase) k =
      out2Word o (laneGuess gbase k) := by
  simp only [out2SliceWord, out2Word, sliceWord_sliceEvalBatch]

theorem out2Word_eq_Rnd (o : Output) (g : W40) :
    out2Word o g = Rnd (S2State (evalCircuit o g)) := by
  simp only [out2Word, out2WordFrom, Rnd, S2State, rippleSum_eq_add]

/-- The word-level out2 predicate (the old full 64-bit check). -/
def out2FullBool (o : Output) (g : W40) : Bool :=
  decide (out2Word o g = o.2)

theorem out2FullBool_iff_Rnd (o : Output) (g : W40) :
    out2FullBool o g = true ↔
      Rnd (S2State (evalCircuit o g)) = o.2 := by
  unfold out2FullBool
  rw [decide_eq_true_eq, out2Word_eq_Rnd]

/-- Bit `i` of the source's 64 comparison steps for lane guess `g`. -/
def out2BitMatch (o : Output) (g : W40) (i : Nat) : Bool :=
  (out2Word o g).getLsbD i == o.2.getLsbD i

theorem out2FullBool_iff_all_bits (o : Output) (g : W40) :
    out2FullBool o g = true ↔
      ∀ i : Nat, i < 64 → out2BitMatch o g i = true := by
  unfold out2FullBool
  rw [decide_eq_true_eq]
  constructor
  · intro h i hi
    unfold out2BitMatch
    rw [h]
    simp
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hb := h i hi
    simpa [out2BitMatch, beq_iff_eq] using hb

theorem out2_no_false_negative (hS2 : S2_eq_step) {o : Output} {g : W40}
    (hacc : AcceptCircuit o g) : out2FullBool o g = true :=
  out2FullBool_iff_Rnd o g |>.mpr (out2SemanticOK_of_accept hS2 hacc)

/-! ## K32 bit-match family, full filter, and early exit -/

/-- One bit of a lane's comparison, as a function of the 512-lane batch. -/
def sliceBitMatch (o : Output) (gbase : W40) (i : Nat) (k : Fin 512) : Bool :=
  (out2SliceWord (sliceEvalBatch o gbase) k).getLsbD i == o.2.getLsbD i

theorem sliceBitMatch_eq (o : Output) (gbase : W40) (i : Nat) (k : Fin 512) :
    sliceBitMatch o gbase i k = out2BitMatch o (laneGuess gbase k) i := by
  unfold sliceBitMatch out2BitMatch
  rw [out2SliceWord_sliceEvalBatch]

theorem not_xor_eq_beq (a b : Bool) : (!(a ^^ b)) = (a == b) := by
  cases a <;> cases b <;> rfl

/-- The sequential `alive2 &= ~(sum4[i] ^ G2_out[i])` update, as a bit-sliced
per-lane function after `n` comparison steps. -/
def aliveBits (o : Output) (gbase : W40) : Nat → Fin 512 → Bool
  | 0, _ => true
  | n + 1, k =>
      aliveBits o gbase n k &&
        (!((out2SliceWord (sliceEvalBatch o gbase) k).getLsbD n ^^
          o.2.getLsbD n))

theorem survives_succ {L : Nat} (bitMatch : Nat → Fin L → Bool) (n : Nat)
    (k : Fin L) :
    survives bitMatch (n + 1) k = (survives bitMatch n k && bitMatch n k) := by
  unfold survives
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    constructor
    · intro i
      exact h ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩
    · exact h ⟨n, Nat.lt_succ_self n⟩
  · intro h i
    by_cases hi : i.val < n
    · exact h.1 ⟨i.val, hi⟩
    · have heq : i.val = n := by omega
      rw [heq]
      exact h.2

theorem aliveBits_eq_survives (o : Output) (gbase : W40) (n : Nat)
    (k : Fin 512) :
    aliveBits o gbase n k = survives (sliceBitMatch o gbase) n k := by
  induction n with
  | zero => simp [aliveBits, survives]
  | succ n ih =>
      rw [aliveBits, ih, survives_succ]
      unfold sliceBitMatch
      rw [not_xor_eq_beq]

theorem survives_sliceBitMatch_64_iff (o : Output) (gbase : W40) (k : Fin 512) :
    survives (sliceBitMatch o gbase) 64 k = true ↔
      out2FullBool o (laneGuess gbase k) = true := by
  unfold survives
  rw [decide_eq_true_eq, out2FullBool_iff_all_bits]
  constructor
  · intro h i hi
    have hb := h ⟨i, hi⟩
    rw [sliceBitMatch_eq] at hb
    exact hb
  · intro h i
    have hb := h i.val i.isLt
    rw [sliceBitMatch_eq]
    exact hb

/-- The full 64-bit lane filter, with no early return. -/
def fullFilter (o : Output) (gbase : W40) : Bool :=
  anyLane (survives (sliceBitMatch o gbase) 64)

theorem fullFilter_true_iff_exists (o : Output) (gbase : W40) :
    fullFilter o gbase = true ↔
      ∃ k : Fin 512, out2FullBool o (laneGuess gbase k) = true := by
  unfold fullFilter anyLane
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, (survives_sliceBitMatch_64_iff o gbase k).mp hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, (survives_sliceBitMatch_64_iff o gbase k).mpr hk⟩

/-- The K32 control flow: compare bits 0..31, return false if all lanes are
dead, otherwise continue through bits 32..63 and OR-reduce `alive2`. -/
def k32Filter (o : Output) (gbase : W40) : Bool :=
  k32Result (sliceBitMatch o gbase)

theorem anyLane_ext {L : Nat} {f g : Fin L → Bool}
    (h : ∀ k, f k = g k) : anyLane f = anyLane g := by
  unfold anyLane
  rw [decide_eq_decide]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← h k]; exact hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [h k]; exact hk⟩

theorem k32Filter_eq_alive (o : Output) (gbase : W40) :
    k32Filter o gbase =
      (if anyLane (aliveBits o gbase 32) then
        anyLane (aliveBits o gbase 64) else false) := by
  unfold k32Filter k32Result
  have h32 : anyLane (aliveBits o gbase 32) =
      anyLane (survives (sliceBitMatch o gbase) 32) := by
    exact anyLane_ext (fun k => aliveBits_eq_survives o gbase 32 k)
  have h64 : anyLane (aliveBits o gbase 64) =
      anyLane (survives (sliceBitMatch o gbase) 64) := by
    exact anyLane_ext (fun k => aliveBits_eq_survives o gbase 64 k)
  rw [h32, h64]

theorem k32Filter_eq_full (o : Output) (gbase : W40) :
    k32Filter o gbase = fullFilter o gbase :=
  k32Result_eq_full (sliceBitMatch o gbase)

theorem k32Filter_true_iff_exists (o : Output) (gbase : W40) :
    k32Filter o gbase = true ↔
      ∃ k : Fin 512, out2FullBool o (laneGuess gbase k) = true := by
  rw [k32Filter_eq_full]
  exact fullFilter_true_iff_exists o gbase

/-! ## K32 result relation and conditional exactness -/

/-- `Ebase o gbase` is the abstract enumeration interface for the K32 outer
loop.  It is left as a parameter until the concrete type/block/delta/lane
enumeration table is Lean-refined. -/
def K32Results (Ebase : Output → W40 → Prop) (o : Output) : State → Prop :=
  fun s =>
    ∃ gbase : W40, Ebase o gbase ∧ k32Filter o gbase = true ∧
      ∃ k : Fin 512,
        AcceptCircuit o (laneGuess gbase k) ∧
        recovered o (laneGuess gbase k) = s

/-- Enumeration interface: every abstract K guess occurs in an enumerated batch. -/
def KBaseEnumerationCoversK (Ebase : Output → W40 → Prop) : Prop :=
  ∀ (o : Output) (g : W40), KPredAt o g →
    ∃ gbase : W40, Ebase o gbase ∧
      ∃ k : Fin 512, laneGuess gbase k = g

/-- Soundness needs no coverage assumptions: the result relation contains the
exact independent `AcceptCircuit` verifier. -/
theorem K32Results_sound (Ebase : Output → W40 → Prop) {o : Output} {s : State}
    (h : K32Results Ebase o s) : Preimage o s := by
  rcases h with ⟨gbase, _hEnum, _hFilter, k, hacc, hrec⟩
  unfold Preimage
  rw [← hrec]
  exact hacc

/-- Reusable converse from an arbitrary coverage statement: every preimage has
a K guess with the same recovered state.  The proof only also needs `hS2` and
the enumeration coverage interface. -/
theorem preimage_subset_K32Results_of_cover
    (Ebase : Output → W40 → Prop)
    (hEnum : KBaseEnumerationCoversK Ebase)
    (hS2 : S2_eq_step)
    (hCover : ∀ {o : Output} {s : State}, Preimage o s →
      ∃ g : W40, KPredAt o g ∧ recovered o g = s)
    {o : Output} {s : State} (hs : Preimage o s) :
    K32Results Ebase o s := by
  obtain ⟨g, hKg, hrec⟩ := hCover hs
  have hacc : AcceptCircuit o g := by
    unfold AcceptCircuit
    rw [hrec]
    exact hs
  have hfilter : out2FullBool o g = true :=
    out2_no_false_negative hS2 hacc
  obtain ⟨gbase, hBase, k, hLane⟩ := hEnum o g hKg
  refine ⟨gbase, hBase, ?_, k, ?_, ?_⟩
  · rw [k32Filter_true_iff_exists]
    refine ⟨k, ?_⟩
    rw [hLane]
    exact hfilter
  · rw [hLane]
    exact hacc
  · rw [hLane]
    exact hrec

/-- K coverage (H1 + A0 + activity laws) plus the proved out2 filter/K32
equivalence gives the converse. -/
theorem preimage_subset_K32Results
    (Ebase : Output → W40 → Prop)
    (hEnum : KBaseEnumerationCoversK Ebase)
    (hH1 : H1) (hS2 : S2_eq_step) (hA0 : CanonicalA0)
    (hAct : ∀ o, KActivityLaws o)
    {o : Output} {s : State} (hs : Preimage o s) :
    K32Results Ebase o s :=
  preimage_subset_K32Results_of_cover Ebase hEnum hS2
    (fun hs => K_cover_recovered hH1 hA0 hAct hs) hs

/-- Exactness from a pre-supplied K coverage statement. -/
theorem K32Results_eq_preimage_of_cover
    (Ebase : Output → W40 → Prop)
    (hEnum : KBaseEnumerationCoversK Ebase)
    (hS2 : S2_eq_step)
    (hCover : ∀ {o : Output} {s : State}, Preimage o s →
      ∃ g : W40, KPredAt o g ∧ recovered o g = s)
    (o : Output) :
    K32Results Ebase o = Preimage o := by
  funext s
  apply propext
  constructor
  · exact K32Results_sound Ebase
  · exact preimage_subset_K32Results_of_cover Ebase hEnum hS2 hCover

/-- Conditional exactness of the K32 results relation.  The `hH1`, `hS2`,
`hA0`, `hAct` premises are the existing circuit/coverage laws; `hEnum` is the
still-unformalized concrete K enumeration table interface. -/
theorem K32Results_eq_preimage
    (Ebase : Output → W40 → Prop)
    (hEnum : KBaseEnumerationCoversK Ebase)
    (hH1 : H1) (hS2 : S2_eq_step) (hA0 : CanonicalA0)
    (hAct : ∀ o, KActivityLaws o) (o : Output) :
    K32Results Ebase o = Preimage o := by
  exact K32Results_eq_preimage_of_cover Ebase hEnum hS2
    (fun hs => K_cover_recovered hH1 hA0 hAct hs) o

end XSinV.Opt
