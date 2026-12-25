import XSinV.Circuit.Wellformed

/-!
# Generic gate-list simulation lemmas

These lemmas turn a topological Boolean circuit into a simulation statement.
They are independent of the particular xsinv gate table; the generated table
only has to pass finite checks in `M1.lean`.
-/

namespace XSinV

/-- Decidable-equality based list membership (does not rely on a `BEq` instance). -/
def memWire (w : Wire) (l : List Wire) : Bool :=
  l.any (fun x => decide (x = w))

theorem memWire_eq_true {w : Wire} {l : List Wire} :
    memWire w l = true ↔ w ∈ l := by
  rw [memWire, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hdec⟩
    rw [decide_eq_true_eq] at hdec
    subst hdec
    exact hx
  · intro hw
    exact ⟨w, hw, by simp⟩

/-- Boolean external-input test using decidable list membership (no BEq trust). -/
def externalInputB (w : Wire) : Bool :=
  (match w.1 with
   | .S1_out => true
   | .S2_out => true
   | _ => false) || memWire w guessInputWires

/-- Topological-order check for one fixed gate list, starting with `defined`
as the wires already known to agree.  External inputs are accepted everywhere. -/
def topoFrom (defined : List Wire) : List Gate → Bool
  | [] => true
  | g :: gs =>
      (g.op.reads.all (fun w => externalInputB w || memWire w defined)) &&
      topoFrom (g.lhs :: defined) gs

theorem topoFrom_nil (defined : List Wire) : topoFrom defined [] = true := rfl

theorem topoFrom_cons (defined : List Wire) (g : Gate) (gs : List Gate) :
    topoFrom defined (g :: gs) =
      ((g.op.reads.all (fun w => externalInputB w || memWire w defined)) &&
        topoFrom (g.lhs :: defined) gs) := rfl

/-- Congruence of the XOR-fold used by `GateOp.eval`. -/
theorem foldl_xor_congr {v w : Valuation} (xs : List Wire) (z : Bool)
    (h : ∀ x ∈ xs, v x = w x) :
    xs.foldl (fun z x => z != v x) z = xs.foldl (fun z x => z != w x) z := by
  induction xs generalizing z with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.foldl_cons]
      rw [h a (by simp)]
      exact ih (z != w a) (fun x hx => h x (by simp [hx]))

/-- Two valuations agreeing on all RHS reads give the same gate output. -/
theorem gateOp_eval_congr {v w : Valuation} {op : GateOp}
    (h : ∀ x ∈ op.reads, v x = w x) : op.eval v = op.eval w := by
  cases op with
  | xor xs =>
      simp only [GateOp.reads] at h
      simp only [GateOp.eval]
      exact foldl_xor_congr xs false h
  | maj x y z =>
      have hx := h x (by simp [GateOp.reads])
      have hy := h y (by simp [GateOp.reads])
      have hz := h z (by simp [GateOp.reads])
      simp [GateOp.eval, hx, hy, hz]
  | band x y =>
      have hx := h x (by simp [GateOp.reads])
      have hy := h y (by simp [GateOp.reads])
      simp [GateOp.eval, hx, hy]
  | copy x =>
      simp [GateOp.eval, h x (by simp [GateOp.reads])]

/-- Generic simulation induction along a topologically ordered gate list.

`hSat` says that the target valuation `canon` satisfies every gate equation.
Starting from agreement on external inputs and on `defined`, executing the
gates yields agreement on external inputs, on `defined`, and on every gate lhs.
No nodup assumption on gate lhs wires is needed: a repeated gate lhs is
overwritten by a value that is again forced to equal `canon`.
-/
theorem runGates_agree
    (gates : List Gate) (defined : List Wire) (v canon : Valuation)
    (hInit : ∀ w, externalInputB w = true → v w = canon w)
    (hDef : ∀ w ∈ defined, v w = canon w)
    (hTopo : topoFrom defined gates = true)
    (hSat : ∀ g ∈ gates, canon g.lhs = g.op.eval canon) :
    ∀ w, externalInputB w = true ∨ w ∈ defined ∨ w ∈ gates.map Gate.lhs →
      runGates gates v w = canon w := by
  induction gates generalizing defined v with
  | nil =>
      intro w hw
      rcases hw with he | hd | hm
      · exact hInit w he
      · exact hDef w hd
      · simp at hm
  | cons g gs ih =>
      rw [topoFrom_cons] at hTopo
      rw [Bool.and_eq_true] at hTopo
      rcases hTopo with ⟨hReadsOK, hTail⟩
      rw [List.all_eq_true] at hReadsOK
      have hReadsV : ∀ x ∈ g.op.reads, v x = canon x := by
        intro x hx
        have hx' := hReadsOK x hx
        rw [Bool.or_eq_true] at hx'
        rcases hx' with he | hd
        · exact hInit x he
        · exact hDef x (memWire_eq_true.mp hd)
      have hEvalV : g.op.eval v = g.op.eval canon := gateOp_eval_congr hReadsV
      have hSatG : canon g.lhs = g.op.eval canon := hSat g (by simp)
      have hDef' : ∀ w ∈ g.lhs :: defined, g.apply v w = canon w := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · rw [applyGate_lhs, hEvalV, ← hSatG]
        · by_cases hEq : w = g.lhs
          · subst hEq
            rw [applyGate_lhs, hEvalV, ← hSatG]
          · rw [applyGate_other v g hEq]
            exact hDef w hw
      have hInit' : ∀ w, externalInputB w = true → g.apply v w = canon w := by
        intro w hw
        by_cases hEq : w = g.lhs
        · subst hEq
          rw [applyGate_lhs, hEvalV, ← hSatG]
        · rw [applyGate_other v g hEq]
          exact hInit w hw
      have hSatTail : ∀ g' ∈ gs, canon g'.lhs = g'.op.eval canon :=
        fun g' hg' => hSat g' (List.mem_cons_of_mem g hg')
      have hrun := ih (g.lhs :: defined) (g.apply v) hInit' hDef' hTail hSatTail
      intro w hw
      rw [runGates_cons]
      apply hrun
      rcases hw with he | hd | hm
      · exact Or.inl he
      · exact Or.inr (Or.inl (List.mem_cons_of_mem g.lhs hd))
      · rcases List.mem_cons.mp hm with rfl | hm'
        · exact Or.inr (Or.inl List.mem_cons_self)
        · exact Or.inr (Or.inr hm')

/-- Executing gates never changes a wire that is not a gate lhs. -/
theorem runGates_unchanged_of_not_mem (gates : List Gate) (v : Valuation) {w : Wire}
    (h : w ∉ gates.map Gate.lhs) : runGates gates v w = v w := by
  induction gates generalizing v with
  | nil => rfl
  | cons g gs ih =>
      rw [runGates_cons]
      have hw : w ∉ gs.map Gate.lhs := by
        intro hm
        apply h
        rcases List.mem_map.mp hm with ⟨a, ha, hfa⟩
        exact List.mem_map.mpr ⟨a, List.mem_cons_of_mem g ha, hfa⟩
      have hne : w ≠ g.lhs := by
        intro he
        apply h
        exact List.mem_map.mpr ⟨g, List.mem_cons_self, he.symm⟩
      rw [ih (g.apply v) hw, applyGate_other v g hne]

/-- After a complete topological gate run with distinct lhs wires and with no
gate writing an external input, every gate equation holds in the final
valuation.  This is the persistence fact used to turn the executable circuit
into Boolean equations for arbitrary guesses. -/
theorem runGates_satisfies
    (gates : List Gate) (defined : List Wire) (v : Valuation)
    (hTopo : topoFrom defined gates = true)
    (hNodup : (gates.map Gate.lhs).Nodup)
    (hDefNot : ∀ w ∈ defined, w ∉ gates.map Gate.lhs)
    (hExtNot : ∀ w, externalInputB w = true → w ∉ gates.map Gate.lhs) :
    ∀ g ∈ gates, runGates gates v g.lhs = g.op.eval (runGates gates v) := by
  induction gates generalizing defined v with
  | nil => intro g hg; simp at hg
  | cons g gs ih =>
      rw [topoFrom_cons] at hTopo
      rw [Bool.and_eq_true] at hTopo
      rcases hTopo with ⟨hReadsOK, hTailTopo⟩
      rw [List.all_eq_true] at hReadsOK
      rw [List.map_cons, List.nodup_cons] at hNodup
      rcases hNodup with ⟨hglNotInTail, hTailNodup⟩
      have hTailSubset : ∀ {x : Wire}, x ∈ gs.map Gate.lhs → x ∈ (g :: gs).map Gate.lhs := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨a, ha, hfa⟩
        exact List.mem_map.mpr ⟨a, List.mem_cons_of_mem g ha, hfa⟩
      have hReadsNotFull : ∀ r ∈ g.op.reads, r ∉ (g :: gs).map Gate.lhs := by
        intro r hr
        have hx := hReadsOK r hr
        rw [Bool.or_eq_true] at hx
        rcases hx with hext | hdef
        · exact hExtNot r hext
        · exact hDefNot r (memWire_eq_true.mp hdef)
      have hReadsNotTail : ∀ r ∈ g.op.reads, r ∉ gs.map Gate.lhs := by
        intro r hr hmem
        exact hReadsNotFull r hr (hTailSubset hmem)
      have hDefNot' : ∀ w ∈ g.lhs :: defined, w ∉ gs.map Gate.lhs := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hglNotInTail
        · intro hmem
          exact hDefNot w hw' (hTailSubset hmem)
      have hExtNot' : ∀ w, externalInputB w = true → w ∉ gs.map Gate.lhs := by
        intro w hw hmem
        exact hExtNot w hw (hTailSubset hmem)
      let v' : Valuation := g.apply v
      have hReadAgree : ∀ r ∈ g.op.reads, runGates gs v' r = v r := by
        intro r hr
        rw [runGates_unchanged_of_not_mem gs v' (hReadsNotTail r hr)]
        have hrne : r ≠ g.lhs := by
          intro he
          apply hReadsNotFull r hr
          rw [he]
          exact List.mem_map.mpr ⟨g, List.mem_cons_self, rfl⟩
        exact applyGate_other v g hrne
      have hLhsFinal : runGates gs v' g.lhs = g.op.eval v := by
        rw [runGates_unchanged_of_not_mem gs v' hglNotInTail]
        exact applyGate_lhs v g
      have hOpEq : g.op.eval (runGates gs v') = g.op.eval v := by
        apply gateOp_eval_congr
        exact hReadAgree
      have hgSat : runGates gs v' g.lhs = g.op.eval (runGates gs v') := by
        rw [hLhsFinal, hOpEq]
      have hTailSat := ih (g.lhs :: defined) v' hTailTopo hTailNodup hDefNot' hExtNot'
      intro h hg
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact hgSat
      · exact hTailSat h hg'

/-- Folding the 40 guess-pin writes leaves a wire untouched if no pin writes it. -/
theorem foldl_setWire_not_mem (l : List GuessPin) (g : W40) (seed : Valuation) {w : Wire}
    (h : ∀ p ∈ l, p.wire ≠ w) :
    l.foldl (fun v p => setWire v p.wire (g.getLsbD p.bit.val)) seed w = seed w := by
  induction l generalizing seed with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.foldl_cons]
      rw [ih (setWire seed p.wire (g.getLsbD p.bit.val))
        (fun q hq => h q (List.mem_cons_of_mem p hq))]
      have hp : p.wire ≠ w := h p (by simp)
      rw [setWire, ite_eq_right_iff]
      intro hEq
      exact absurd hEq.symm hp

/-- If pin wires are distinct, the write for pin `p` is the last word on `p.wire`. -/
theorem foldl_setWire_eq_of_mem (l : List GuessPin) (g : W40) (seed : Valuation)
    (p : GuessPin) (hp : p ∈ l) (hnodup : (l.map GuessPin.wire).Nodup) :
    l.foldl (fun v q => setWire v q.wire (g.getLsbD q.bit.val)) seed p.wire =
      g.getLsbD p.bit.val := by
  induction l generalizing seed with
  | nil => simp at hp
  | cons q qs ih =>
      rw [List.map_cons, List.nodup_cons] at hnodup
      rcases hnodup with ⟨hqnot, hnodupq⟩
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hp with rfl | hp'
      · rw [foldl_setWire_not_mem qs g (setWire seed p.wire (g.getLsbD p.bit.val)) ?_]
        · simp [setWire]
        · intro r hr hEq
          apply hqnot
          rw [List.mem_map]
          exact ⟨r, hr, hEq⟩
      · exact ih (setWire seed q.wire (g.getLsbD q.bit.val)) hp' hnodupq

end XSinV
