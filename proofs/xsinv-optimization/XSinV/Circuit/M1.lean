import XSinV.Circuit.Simulation
import Std.Tactic.BVDecide

/-!
# Milestone M1: discharging H1 for the generated 600-gate cutset

The gate-equation check is one `bv_decide` proof.  In Lean 4.37.1 `bv_decide`
adds a local native-checker axiom (`..._native.bv_decide.ax_...`), so this is a
trusted-compiled-checker boundary, **not** a kernel-only or kernel-checked LRAT
proof.  The remaining small finite facts are checked by kernel `decide` or
proved structurally below.  The acceptance predicate used by the set theorems
is the semantic true-output check only (see `AcceptCircuit` in `Eval.lean`); it
does not include the 40 `carryChecks` or the literal harness preflight.
-/

namespace XSinV

/-- One canonical gate equation, as a computable Bool test. -/
def gateEqB (lo hi : W64) (g : Gate) : Bool :=
  canonicalWires { lo := lo, hi := hi } g.lhs ==
    g.op.eval (canonicalWires { lo := lo, hi := hi })

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem gateEqB_all (lo hi : W64) : CutsetCircuit.all (gateEqB lo hi) = true := by
  unfold CutsetCircuit
  simp only [List.all_cons, List.all_nil, gateEqB,
    canonicalWires, rotl, carryMask, maj3, GateOp.eval, List.foldl, wire]
  bv_decide

/-- Every generated gate equation is satisfied by the arithmetic valuation. -/
theorem allGatesSat (s : State) (g : Gate) (hg : g ∈ CutsetCircuit) :
    canonicalWires s g.lhs = g.op.eval (canonicalWires s) := by
  rcases s with ⟨lo, hi⟩
  have h := (List.all_eq_true.mp (gateEqB_all lo hi)) g hg
  simpa [gateEqB] using h

-- Small generated-table facts re-proved by kernel reduction (no `native_decide`).

set_option maxRecDepth 10000 in
theorem guessWires_nodup_kernel : (guessPins.map GuessPin.wire).Nodup := by decide

set_option maxRecDepth 10000 in
theorem guessPins_lookup_index :
    (List.finRange 40).all (fun i =>
      match guessPins[i.val]? with
      | some p => p.bit.val == i.val
      | none => false) = true := by decide

theorem guessPins_getElem?_of_mem {p : GuessPin} (hp : p ∈ guessPins) :
    guessPins[p.bit.val]? = some p := by
  rw [List.mem_iff_getElem] at hp
  rcases hp with ⟨j, hj, hpj⟩
  have hj40 : j < 40 := by
    simpa [guessPins_length] using hj
  have hall := List.all_eq_true.mp guessPins_lookup_index
    ⟨j, hj40⟩ (List.mem_finRange _)
  have hget : guessPins[j]? = some p := by
    rw [List.getElem?_eq_getElem hj]
    exact congrArg some hpj
  rw [hget] at hall
  have hbit : p.bit.val = j := by
    simpa using hall
  rw [hbit]
  exact hget

/-- Reading the little-endian bit of `canonicalGuess` at a pin gives that pin's wire. -/
theorem canonicalGuess_getLsbD (s : State) (p : GuessPin) (hp : p ∈ guessPins) :
    (canonicalGuess s).getLsbD p.bit.val = canonicalWires s p.wire := by
  unfold canonicalGuess
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  rw [List.getElem?_map, guessPins_getElem?_of_mem hp]
  simp

/-- No guessed pin writes an output wire (`S1_out` or `S2_out`). -/
def guessPinNotOut (p : GuessPin) : Bool :=
  match p.wire.1 with
  | .S1_out => false
  | .S2_out => false
  | _ => true

set_option maxRecDepth 10000 in
theorem guessPins_no_output : guessPins.all guessPinNotOut = true := by decide

theorem guessPin_wire_not_out {p : GuessPin} (hp : p ∈ guessPins) :
    p.wire.1 ≠ .S1_out ∧ p.wire.1 ≠ .S2_out := by
  have h := List.all_eq_true.mp guessPins_no_output p hp
  unfold guessPinNotOut at h
  cases hg : p.wire.1 <;> simp_all

theorem initialValuation_out_wire (s : State) (grp : WireGroup) (i : Fin 64)
    (hgrp : grp = .S1_out ∨ grp = .S2_out) :
    initialValuation (Out s) (canonicalGuess s) (grp, i) = canonicalWires s (grp, i) := by
  unfold initialValuation
  have hnot : ∀ p ∈ guessPins, p.wire ≠ (grp, i) := by
    intro p hp hEq
    have hno := guessPin_wire_not_out hp
    have hgrpEq : p.wire.1 = grp := by rw [hEq]
    rcases hgrp with rfl | rfl
    · exact hno.1 hgrpEq
    · exact hno.2 hgrpEq
  rw [foldl_setWire_not_mem guessPins (canonicalGuess s) (outputSeed (Out s)) hnot]
  rcases hgrp with rfl | rfl <;> simp [outputSeed, canonicalWires, Out, Rnd, Step]

theorem initialValuation_of_mem_guessInput (s : State) {w : Wire}
    (hw : w ∈ guessInputWires) :
    initialValuation (Out s) (canonicalGuess s) w = canonicalWires s w := by
  rcases List.mem_map.mp hw with ⟨p, hp, hEq⟩
  rw [← hEq]
  unfold initialValuation
  rw [foldl_setWire_eq_of_mem guessPins (canonicalGuess s) (outputSeed (Out s))
    p hp guessWires_nodup_kernel]
  exact canonicalGuess_getLsbD s p hp

theorem initialValuation_external (s : State) {w : Wire} (hw : externalInputB w = true) :
    initialValuation (Out s) (canonicalGuess s) w = canonicalWires s w := by
  rcases w with ⟨grp, i⟩
  cases grp with
  | S1_out => exact initialValuation_out_wire s .S1_out i (Or.inl rfl)
  | S2_out => exact initialValuation_out_wire s .S2_out i (Or.inr rfl)
  | S1_lo =>
      exact initialValuation_of_mem_guessInput s
        (memWire_eq_true.mp (by simpa [externalInputB] using hw))
  | S1_hi =>
      exact initialValuation_of_mem_guessInput s
        (memWire_eq_true.mp (by simpa [externalInputB] using hw))
  | S1_ca =>
      exact initialValuation_of_mem_guessInput s
        (memWire_eq_true.mp (by simpa [externalInputB] using hw))
  | S1_is =>
      exact initialValuation_of_mem_guessInput s
        (memWire_eq_true.mp (by simpa [externalInputB] using hw))
  | S1_cb =>
      exact initialValuation_of_mem_guessInput s
        (memWire_eq_true.mp (by simpa [externalInputB] using hw))
  | S2_lo =>
      exact initialValuation_of_mem_guessInput s
        (memWire_eq_true.mp (by simpa [externalInputB] using hw))
  | S2_hi =>
      exact initialValuation_of_mem_guessInput s
        (memWire_eq_true.mp (by simpa [externalInputB] using hw))
  | S2_ca =>
      exact initialValuation_of_mem_guessInput s
        (memWire_eq_true.mp (by simpa [externalInputB] using hw))
  | S2_is =>
      exact initialValuation_of_mem_guessInput s
        (memWire_eq_true.mp (by simpa [externalInputB] using hw))
  | S2_cb =>
      exact initialValuation_of_mem_guessInput s
        (memWire_eq_true.mp (by simpa [externalInputB] using hw))

-- Finite checks of the particular table, by kernel reduction.

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem topoFrom_nil_CutsetCircuit : topoFrom [] CutsetCircuit = true := by decide

/-- No gate writes an external output/guess input. -/
def gateLhsNoExternalB : Bool := gateLhsWires.all (fun w => !externalInputB w)

set_option maxRecDepth 10000 in
theorem gateLhsNoExternal_true : gateLhsNoExternalB = true := by decide

theorem gateLhs_notExternal {w : Wire} (hw : w ∈ gateLhsWires) :
    externalInputB w ≠ true := by
  intro he
  have h := List.all_eq_true.mp gateLhsNoExternal_true w hw
  simp [gateLhsNoExternalB, he] at h

-- Coverage is certified by a 12 x 64 bitmask computed by one pass over the
-- table.  The kernel evaluation of this mask check is fast and tiny, unlike a
-- direct `allWires.all` membership scan.

def groupIndex : WireGroup → Nat
  | .S1_lo => 0 | .S1_hi => 1 | .S1_ca => 2 | .S1_is => 3 | .S1_cb => 4 | .S1_out => 5
  | .S2_lo => 6 | .S2_hi => 7 | .S2_ca => 8 | .S2_is => 9 | .S2_cb => 10 | .S2_out => 11

def wireIndex (w : Wire) : Nat := groupIndex w.1 * 64 + w.2.val

theorem wireIndex_lt (w : Wire) : wireIndex w < 768 := by
  have hbit := w.2.isLt
  have hgrp : groupIndex w.1 < 12 := by cases w.1 <;> decide
  unfold wireIndex
  omega

theorem wireIndex_inj : Function.Injective wireIndex := by
  intro a b h
  rcases a with ⟨ga, ia⟩
  rcases b with ⟨gb, ib⟩
  have hia := ia.isLt
  have hib := ib.isLt
  cases ga <;> cases gb <;> simp [wireIndex, groupIndex] at h ⊢
  all_goals (try omega)
  all_goals (apply Fin.ext; omega)

theorem bitOne_getLsbD (a i : Fin 64) :
    ((1#64 <<< a.val).getLsbD i.val) = decide (a = i) := by
  rw [BitVec.getLsbD_shiftLeft]
  simp only [BitVec.getLsbD_one, i.isLt, decide_true, Bool.true_and]
  have h64 : 0 < 64 := by decide
  simp only [h64, decide_true, Bool.true_and]
  by_cases h : a = i
  · subst h
    simp
  · have hdec : decide (a = i) = false := decide_eq_false h
    rw [hdec]
    by_cases hlt : i.val < a.val
    · have hd : decide (i.val < a.val) = true := decide_eq_true hlt
      have hsub : i.val - a.val = 0 := by omega
      simp [hd]
    · have hlt' : ¬ i.val < a.val := hlt
      have hsub : i.val - a.val ≠ 0 := by omega
      have hd : decide (i.val < a.val) = false := decide_eq_false hlt'
      have hd2 : decide (i.val - a.val = 0) = false := decide_eq_false hsub
      simp [hd, hd2]

theorem bitOne768_getLsbD (a i : Fin 768) :
    ((1#768 <<< a.val).getLsbD i.val) = decide (a = i) := by
  rw [BitVec.getLsbD_shiftLeft]
  simp only [BitVec.getLsbD_one, i.isLt, decide_true, Bool.true_and]
  have h768 : 0 < 768 := by decide
  simp only [h768, decide_true, Bool.true_and]
  by_cases h : a = i
  · subst h
    simp
  · have hdec : decide (a = i) = false := decide_eq_false h
    rw [hdec]
    by_cases hlt : i.val < a.val
    · have hd : decide (i.val < a.val) = true := decide_eq_true hlt
      have hsub : i.val - a.val = 0 := by omega
      simp [hd]
    · have hlt' : ¬ i.val < a.val := hlt
      have hsub : i.val - a.val ≠ 0 := by omega
      have hd : decide (i.val < a.val) = false := decide_eq_false hlt'
      have hd2 : decide (i.val - a.val = 0) = false := decide_eq_false hsub
      simp [hd, hd2]

def bitOfWire (w : Wire) : BitVec 768 := 1#768 <<< wireIndex w

theorem bitOfWire_getLsbD (a b : Wire) :
    (bitOfWire a).getLsbD (wireIndex b) = decide (a = b) := by
  unfold bitOfWire
  have h := bitOne768_getLsbD ⟨wireIndex a, wireIndex_lt a⟩ ⟨wireIndex b, wireIndex_lt b⟩
  have hidx : wireIndex a = wireIndex b ↔ a = b := by
    constructor
    · intro heq; exact wireIndex_inj heq
    · intro heq; rw [heq]
  simpa [hidx] using h

/-- Linear-time duplicate check: scan gate lhs wires and set their 768-bit
index bit; a set bit already present means a duplicate. -/
def nodupMaskAux (m : BitVec 768) : List Gate → Bool
  | [] => true
  | g :: gs =>
      (!(m.getLsbD (wireIndex g.lhs))) &&
      nodupMaskAux (m ||| bitOfWire g.lhs) gs

def gateLhsNodupMaskOK : Bool := nodupMaskAux 0#768 CutsetCircuit

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem gateLhsNodupMaskOK_true : gateLhsNodupMaskOK = true := by decide

theorem nodupMaskAux_true_not_mem_index
    (m : BitVec 768) (gates : List Gate)
    (h : nodupMaskAux m gates = true) {i : Nat}
    (hm : m.getLsbD i = true) :
    ∀ g ∈ gates, wireIndex g.lhs ≠ i := by
  induction gates generalizing m with
  | nil => intro g hg; simp at hg
  | cons g gs ih =>
      simp only [nodupMaskAux, Bool.and_eq_true] at h
      rcases h with ⟨hnot, htail⟩
      have hfalse : m.getLsbD (wireIndex g.lhs) = false := by simpa using hnot
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · intro heq
        rw [heq] at hfalse
        rw [hm] at hfalse
        simp at hfalse
      · have hm' : (m ||| bitOfWire g.lhs).getLsbD i = true := by
          rw [BitVec.getLsbD_or, hm, Bool.true_or]
        exact ih (m ||| bitOfWire g.lhs) htail hm' x hx'

theorem nodupMaskAux_sound (m : BitVec 768) (gates : List Gate)
    (h : nodupMaskAux m gates = true)
    (hm0 : ∀ g ∈ gates, m.getLsbD (wireIndex g.lhs) = false) :
    (gates.map Gate.lhs).Nodup := by
  induction gates generalizing m with
  | nil => simp
  | cons g gs ih =>
      simp only [nodupMaskAux, Bool.and_eq_true] at h
      rcases h with ⟨hnot, htail⟩
      have hfalse : m.getLsbD (wireIndex g.lhs) = false := by simpa using hnot
      have hmono : (m ||| bitOfWire g.lhs).getLsbD (wireIndex g.lhs) = true := by
        rw [BitVec.getLsbD_or, hfalse, bitOfWire_getLsbD]
        simp
      have hnotMem := nodupMaskAux_true_not_mem_index (m ||| bitOfWire g.lhs) gs htail hmono
      have hglmem : g.lhs ∉ gs.map Gate.lhs := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨a, ha, hfa⟩
        exact (hnotMem a ha) (by rw [hfa])
      have hm' : ∀ x ∈ gs, (m ||| bitOfWire g.lhs).getLsbD (wireIndex x.lhs) = false := by
        intro x hx
        have hmx : m.getLsbD (wireIndex x.lhs) = false :=
          hm0 x (List.mem_cons_of_mem g hx)
        have hne : g.lhs ≠ x.lhs := by
          intro heq
          exact (hnotMem x hx) (by rw [heq])
        rw [BitVec.getLsbD_or, hmx, Bool.false_or, bitOfWire_getLsbD]
        exact decide_eq_false hne
      have hnTail := ih (m ||| bitOfWire g.lhs) htail hm'
      rw [List.map_cons, List.nodup_cons]
      exact ⟨hglmem, hnTail⟩

theorem cutset_lhs_nodup_kernel : (CutsetCircuit.map Gate.lhs).Nodup := by
  apply nodupMaskAux_sound 0#768 CutsetCircuit
  · simpa [gateLhsNodupMaskOK] using gateLhsNodupMaskOK_true
  · intro g hg
    simp

def maskOfGroup (grp : WireGroup) (l : List Wire) : BitVec 64 :=
  l.foldl (fun m w => if w.1 = grp then m ||| (1#64 <<< w.2.val) else m) 0#64

theorem maskFold_getLsbD (grp : WireGroup) (l : List Wire) (m : BitVec 64) (i : Fin 64) :
    (l.foldl (fun m w => if w.1 = grp then m ||| (1#64 <<< w.2.val) else m) m).getLsbD i.val
      = (m.getLsbD i.val || l.any (fun w => decide (w.1 = grp) && decide (w.2 = i))) := by
  induction l generalizing m with
  | nil => simp
  | cons a as ih =>
      rw [List.foldl_cons]
      rw [ih]
      by_cases hg : a.1 = grp
      · rw [if_pos hg, BitVec.getLsbD_or, bitOne_getLsbD]
        simp only [List.any_cons, decide_true, Bool.true_and, hg]
        rw [Bool.or_assoc]
      · rw [if_neg hg]
        simp only [List.any_cons, hg, decide_false, Bool.false_and, Bool.false_or]

theorem maskOfGroup_getLsbD (grp : WireGroup) (l : List Wire) (i : Fin 64) :
    (maskOfGroup grp l).getLsbD i.val
      = l.any (fun w => decide (w.1 = grp) && decide (w.2 = i)) := by
  unfold maskOfGroup
  simpa using maskFold_getLsbD grp l 0#64 i

theorem maskOfGroup_getLsbD_true_iff (grp : WireGroup) (l : List Wire) (i : Fin 64) :
    (maskOfGroup grp l).getLsbD i.val = true ↔ ∃ w ∈ l, w.1 = grp ∧ w.2 = i := by
  rw [maskOfGroup_getLsbD, List.any_eq_true]
  constructor
  · rintro ⟨w, hw, hb⟩
    rw [Bool.and_eq_true] at hb
    rcases hb with ⟨h1, h2⟩
    rw [decide_eq_true_eq] at h1 h2
    exact ⟨w, hw, h1, h2⟩
  · rintro ⟨w, hw, h1, h2⟩
    exact ⟨w, hw, by simp [h1, h2]⟩

def inputMaskFor (grp : WireGroup) : BitVec 64 :=
  if grp = .S1_out ∨ grp = .S2_out then BitVec.allOnes 64
  else maskOfGroup grp guessInputWires

def coveredMask (grp : WireGroup) : BitVec 64 :=
  maskOfGroup grp gateLhsWires ||| inputMaskFor grp

def coverageMaskOK : Bool :=
  groupsInOrder.all (fun grp => coveredMask grp == BitVec.allOnes 64)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem coverageMaskOK_true : coverageMaskOK = true := by decide

theorem grp_mem_groupsInOrder (grp : WireGroup) : grp ∈ groupsInOrder := by
  cases grp <;> simp [groupsInOrder]

/-- Every wire is either an external output/guess input or a gate lhs. -/
theorem wire_covered (w : Wire) : externalInputB w = true ∨ w ∈ gateLhsWires := by
  rcases w with ⟨grp, i⟩
  by_cases he : externalInputB (grp, i) = true
  · exact Or.inl he
  · right
    have hb := List.all_eq_true.mp coverageMaskOK_true grp (grp_mem_groupsInOrder grp)
    have hmaskEq : coveredMask grp = BitVec.allOnes 64 := by
      simpa using hb
    have hall : (BitVec.allOnes 64).getLsbD i.val = true := by
      rw [BitVec.getLsbD_allOnes]
      exact decide_eq_true i.isLt
    have hbit : (coveredMask grp).getLsbD i.val = true := by
      rw [hmaskEq]
      exact hall
    unfold coveredMask at hbit
    rw [BitVec.getLsbD_or, Bool.or_eq_true] at hbit
    rcases hbit with hg | hi
    · rcases (maskOfGroup_getLsbD_true_iff grp gateLhsWires i).mp hg with ⟨w', hw', hgrp', hi'⟩
      have hwEq : w' = (grp, i) := by
        rcases w' with ⟨g', j⟩
        simp_all
      rw [← hwEq]
      exact hw'
    · exfalso
      apply he
      unfold inputMaskFor at hi
      by_cases hout : grp = .S1_out ∨ grp = .S2_out
      · rcases hout with rfl | rfl <;> simp [externalInputB]
      · simp only [if_neg hout] at hi
        rcases (maskOfGroup_getLsbD_true_iff grp guessInputWires i).mp hi with ⟨w', hw', hgrp', hi'⟩
        have hwEq : w' = (grp, i) := by
          rcases w' with ⟨g', j⟩
          simp_all
        have hmem : (grp, i) ∈ guessInputWires := by rw [← hwEq]; exact hw'
        have hmB : memWire (grp, i) guessInputWires = true := memWire_eq_true.mpr hmem
        unfold externalInputB
        simp [hmB]

/-- Milestone M1: H1 is proved for the generated 600-gate circuit. -/
theorem H1_holds : H1 := by
  intro s w
  unfold evalCircuit
  have hInit : ∀ x, externalInputB x = true →
      initialValuation (Out s) (canonicalGuess s) x = canonicalWires s x :=
    fun x hx => initialValuation_external s hx
  have hrun := runGates_agree CutsetCircuit [] (initialValuation (Out s) (canonicalGuess s))
    (canonicalWires s) hInit (by simp) topoFrom_nil_CutsetCircuit (allGatesSat s)
  rcases wire_covered w with he | hm
  · exact hrun w (Or.inl he)
  · exact hrun w (Or.inr (Or.inr hm))

/-- The final valuation of the executable circuit satisfies all 600 gate
equations, for arbitrary outputs and guesses. -/
theorem evalCircuit_satisfies (o : Output) (g : W40) :
    ∀ gate ∈ CutsetCircuit,
      evalCircuit o g gate.lhs = gate.op.eval (evalCircuit o g) := by
  intro gate hg
  unfold evalCircuit
  exact runGates_satisfies CutsetCircuit [] (initialValuation o g)
    topoFrom_nil_CutsetCircuit cutset_lhs_nodup_kernel (by simp)
    (fun w hw hmem => gateLhs_notExternal hmem hw) gate hg

end XSinV
