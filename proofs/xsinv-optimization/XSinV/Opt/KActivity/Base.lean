import XSinV.Opt.KCover
import XSinV.Circuit.M1

/-!
# Word-level bridge for the K activity laws

This file contains the kernel-checked bridge between the executable 600-gate
valuation (`evalCircuit`) and arbitrary twelve-word valuations satisfying all
gate equations.  The per-law Boolean implications are kept in separate modules
so that their `bv_decide` certificates are isolated.
-/

namespace XSinV.Opt

open XSinV

/-- Carry-advance bit of the first addition: `S1_ca[k] xor S1_is[k+1]`. -/
def AWord (ca sum : W64) (k : Nat) : Bool :=
  ca.getLsbD k ^^ sum.getLsbD (k + 1)

/-- Carry-advance bit of the second addition: `S2_ca[k] xor S2_is[k+1]`. -/
def BWord (ca sum : W64) (k : Nat) : Bool :=
  ca.getLsbD k ^^ sum.getLsbD (k + 1)

def AAct (o : Output) (g : W40) (k : Nat) : Bool :=
  AWord (wireWord (evalCircuit o g) .S1_ca)
    (wireWord (evalCircuit o g) .S1_is) k

def BAct (o : Output) (g : W40) (k : Nat) : Bool :=
  BWord (wireWord (evalCircuit o g) .S2_ca)
    (wireWord (evalCircuit o g) .S2_is) k

def DAct (o : Output) (g : W40) : Bool :=
  dLinBit g ^^ (wireWord (evalCircuit o g) .S1_out).getLsbD 47

def AProduct (o : Output) (g : W40) : Bool :=
  AAct o g 30 && AAct o g 31 && AAct o g 32 && AAct o g 33

def BProduct (o : Output) (g : W40) : Bool :=
  BAct o g 14 && BAct o g 15 && BAct o g 16

/-- Valuation induced by twelve arbitrary 64-bit wire-group words. -/
def vOfWordsA (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : W64) (w : Wire) : Bool :=
  (match w.1 with
   | .S1_lo => w0 | .S1_hi => w1 | .S1_ca => w2 | .S1_is => w3
   | .S1_cb => w4 | .S1_out => w5 | .S2_lo => w6 | .S2_hi => w7
   | .S2_ca => w8 | .S2_is => w9 | .S2_cb => w10 | .S2_out => w11).getLsbD w.2.val

/-- All 600 gate equations, as one Boolean test on a word valuation. -/
def allGatesWordsA (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : W64) : Bool :=
  CutsetCircuit.all (fun gate =>
    (vOfWordsA w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 gate.lhs ==
      gate.op.eval (vOfWordsA w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11)))

/-- The forty guessed input pins agree with the forty bits of `g`. -/
def pinMatchA (v : Valuation) (g : W40) : Bool :=
  guessPins.all (fun p => v p.wire == g.getLsbD p.bit.val)

theorem vOfWordsA_wireWord (v : Valuation) :
    vOfWordsA (wireWord v .S1_lo) (wireWord v .S1_hi)
      (wireWord v .S1_ca) (wireWord v .S1_is)
      (wireWord v .S1_cb) (wireWord v .S1_out)
      (wireWord v .S2_lo) (wireWord v .S2_hi)
      (wireWord v .S2_ca) (wireWord v .S2_is)
      (wireWord v .S2_cb) (wireWord v .S2_out) = v := by
  funext w
  rcases w with ⟨grp, i⟩
  cases grp <;>
    (simp only [vOfWordsA, wireWord];
     rw [wordOfBits_getLsbD _ i.val i.isLt])

theorem allGatesWordsA_of_satisfies (v : Valuation)
    (hv : ∀ gate ∈ CutsetCircuit, v gate.lhs = gate.op.eval v) :
    allGatesWordsA (wireWord v .S1_lo) (wireWord v .S1_hi)
      (wireWord v .S1_ca) (wireWord v .S1_is)
      (wireWord v .S1_cb) (wireWord v .S1_out)
      (wireWord v .S2_lo) (wireWord v .S2_hi)
      (wireWord v .S2_ca) (wireWord v .S2_is)
      (wireWord v .S2_cb) (wireWord v .S2_out) = true := by
  unfold allGatesWordsA
  rw [List.all_eq_true]
  intro gate hg
  rw [vOfWordsA_wireWord]
  simp [hv gate hg]

theorem evalCircuit_guessPin (o : Output) (g : W40) (p : GuessPin) (hp : p ∈ guessPins) :
    evalCircuit o g p.wire = g.getLsbD p.bit.val := by
  have hnot : p.wire ∉ CutsetCircuit.map Gate.lhs := by
    intro hmem
    have hno := gateLhs_notExternal hmem
    apply hno
    have hmemGuess : p.wire ∈ guessInputWires := by
      unfold guessInputWires
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    have hm : memWire p.wire guessInputWires = true := memWire_eq_true.mpr hmemGuess
    have hnoOut := guessPin_wire_not_out hp
    simp [externalInputB, hm, hnoOut.1, hnoOut.2]
  unfold evalCircuit
  rw [runGates_unchanged_of_not_mem CutsetCircuit (initialValuation o g) hnot]
  unfold initialValuation
  rw [foldl_setWire_eq_of_mem guessPins g (outputSeed o) p hp guessWires_nodup_kernel]

theorem pinMatchA_evalCircuit (o : Output) (g : W40) :
    pinMatchA (evalCircuit o g) g = true := by
  unfold pinMatchA
  rw [List.all_eq_true]
  intro p hp
  rw [evalCircuit_guessPin o g p hp]
  simp

theorem allGatesWordsA_evalCircuit (o : Output) (g : W40) :
    allGatesWordsA
      (wireWord (evalCircuit o g) .S1_lo) (wireWord (evalCircuit o g) .S1_hi)
      (wireWord (evalCircuit o g) .S1_ca) (wireWord (evalCircuit o g) .S1_is)
      (wireWord (evalCircuit o g) .S1_cb) (wireWord (evalCircuit o g) .S1_out)
      (wireWord (evalCircuit o g) .S2_lo) (wireWord (evalCircuit o g) .S2_hi)
      (wireWord (evalCircuit o g) .S2_ca) (wireWord (evalCircuit o g) .S2_is)
      (wireWord (evalCircuit o g) .S2_cb) (wireWord (evalCircuit o g) .S2_out) = true :=
  allGatesWordsA_of_satisfies _ (evalCircuit_satisfies o g)

theorem pinMatchA_words_evalCircuit (o : Output) (g : W40) :
    pinMatchA
      (vOfWordsA
        (wireWord (evalCircuit o g) .S1_lo) (wireWord (evalCircuit o g) .S1_hi)
        (wireWord (evalCircuit o g) .S1_ca) (wireWord (evalCircuit o g) .S1_is)
        (wireWord (evalCircuit o g) .S1_cb) (wireWord (evalCircuit o g) .S1_out)
        (wireWord (evalCircuit o g) .S2_lo) (wireWord (evalCircuit o g) .S2_hi)
        (wireWord (evalCircuit o g) .S2_ca) (wireWord (evalCircuit o g) .S2_is)
        (wireWord (evalCircuit o g) .S2_cb) (wireWord (evalCircuit o g) .S2_out)) g = true := by
  rw [vOfWordsA_wireWord]
  exact pinMatchA_evalCircuit o g

/-- `G_i` is exactly the conjunction of the two recovered-word equality tests. -/
theorem G_eq_and_beq (o : Output) (g : W40) (i : Fin 10) :
    G o g i =
      (((wireWord (evalCircuit o (g ^^^ atom i)) .S1_lo) ==
          (wireWord (evalCircuit o g) .S1_lo)) &&
       ((wireWord (evalCircuit o (g ^^^ atom i)) .S1_hi) ==
          (wireWord (evalCircuit o g) .S1_hi))) := by
  simp [G, flipGuess, recovered, Bool.beq_eq_decide_eq]

theorem evalCircuit_out1 (o : Output) (g : W40) :
    wireWord (evalCircuit o g) .S1_out = o.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [wireWord, wordOfBits_getLsbD _ i hi]
  have hval : evalCircuit o g (wire .S1_out ⟨i, hi⟩) = o.1.getLsbD i := by
    have hnot : (wire .S1_out ⟨i, hi⟩) ∉ CutsetCircuit.map Gate.lhs := by
      intro hmem
      exact (gateLhs_notExternal hmem) (by simp [externalInputB, wire])
    unfold evalCircuit
    rw [runGates_unchanged_of_not_mem CutsetCircuit (initialValuation o g) hnot]
    unfold initialValuation
    rw [foldl_setWire_not_mem guessPins g (outputSeed o) (by
      intro p hp heq
      have hno := guessPin_wire_not_out hp
      exact hno.1 (congrArg Prod.fst heq))]
    simp [outputSeed, wire]
  simpa [wire] using hval

theorem evalCircuit_out2 (o : Output) (g : W40) :
    wireWord (evalCircuit o g) .S2_out = o.2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [wireWord, wordOfBits_getLsbD _ i hi]
  have hval : evalCircuit o g (wire .S2_out ⟨i, hi⟩) = o.2.getLsbD i := by
    have hnot : (wire .S2_out ⟨i, hi⟩) ∉ CutsetCircuit.map Gate.lhs := by
      intro hmem
      exact (gateLhs_notExternal hmem) (by simp [externalInputB, wire])
    unfold evalCircuit
    rw [runGates_unchanged_of_not_mem CutsetCircuit (initialValuation o g) hnot]
    unfold initialValuation
    rw [foldl_setWire_not_mem guessPins g (outputSeed o) (by
      intro p hp heq
      have hno := guessPin_wire_not_out hp
      exact hno.2 (congrArg Prod.fst heq))]
    simp [outputSeed, wire]
  simpa [wire] using hval

end XSinV.Opt
