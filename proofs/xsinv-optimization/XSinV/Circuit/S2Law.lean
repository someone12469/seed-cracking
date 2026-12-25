import XSinV.Circuit.M1
import Std.Tactic.BVDecide

/-!
# Arbitrary-guess S2-step law

The final valuation of the executable cutset satisfies every gate equation
(`evalCircuit_satisfies`).  The pure Boolean implication below uses all 600
gate equations as hypotheses and proves S2 = Step(S1) for an arbitrary
12-word valuation.  The actual proof is supplied to Lean as one `bv_decide`
reflection proof (same trusted-native-checker boundary as `gateEqB_all`).
-/

namespace XSinV

/-- Valuation induced by twelve arbitrary 64-bit wire-group words. -/
def vOfWords (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : W64) (w : Wire) : Bool :=
  (match w.1 with
   | .S1_lo => w0
   | .S1_hi => w1
   | .S1_ca => w2
   | .S1_is => w3
   | .S1_cb => w4
   | .S1_out => w5
   | .S2_lo => w6
   | .S2_hi => w7
   | .S2_ca => w8
   | .S2_is => w9
   | .S2_cb => w10
   | .S2_out => w11).getLsbD w.2.val

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3000000 in
theorem gate_sat_implies_step_words
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : W64)
    (h : CutsetCircuit.all (fun g =>
      (vOfWords w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 g.lhs ==
        g.op.eval (vOfWords w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11))) = true) :
    ((w6 == (rotl w0 49 ^^^ (w0 ^^^ w1) ^^^ ((w0 ^^^ w1) <<< 21))) &&
      (w7 == rotl (w0 ^^^ w1) 28)) = true := by
  unfold CutsetCircuit at h
  simp only [List.all_cons, List.all_nil, vOfWords, GateOp.eval, List.foldl, wire,
    maj3, rotl] at h ⊢
  bv_decide

/-- Milestone: the arbitrary-guess S2-step law of the generated circuit. -/
theorem S2_eq_step_holds : S2_eq_step := by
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
  have hstepBool := gate_sat_implies_step_words w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 hb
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

end XSinV
