import XSinV.Circuit.Laws

/-!
# Structural checks via `native_decide` (native-evaluator TCB)

These are finite `native_decide` proofs over the 600-gate literal list.  They
are **not** kernel-checked: each carries a named native-decide axiom (see
`AxiomAudit.lean`).  They validate the generated table's shape and wiring, but
not that the table equals the C++ source (the extraction boundary is recorded
in `CircuitProvenance.json`).
-/

namespace XSinV

def isXorGate : Gate → Bool
  | ⟨_, .xor _⟩ => true
  | _ => false

def isMajGate : Gate → Bool
  | ⟨_, .maj _ _ _⟩ => true
  | _ => false

def isBandGate : Gate → Bool
  | ⟨_, .band _ _⟩ => true
  | _ => false

def isCopyGate : Gate → Bool
  | ⟨_, .copy _⟩ => true
  | _ => false

theorem cutset_length : CutsetCircuit.length = 600 := by native_decide

theorem cutset_op_census :
    (CutsetCircuit.filter isXorGate).length = 383 ∧
    (CutsetCircuit.filter isMajGate).length = 212 ∧
    (CutsetCircuit.filter isBandGate).length = 4 ∧
    (CutsetCircuit.filter isCopyGate).length = 1 := by native_decide

theorem cutset_lhs_nodup : (CutsetCircuit.map Gate.lhs).Nodup := by native_decide

theorem guessPins_bits :
    (guessPins.map (fun p => p.bit.val)) = List.range 40 := by native_decide

theorem guessWires_nodup : (guessPins.map GuessPin.wire).Nodup := by native_decide

theorem carryChecks_length : carryChecks.length = 40 := by native_decide

def groupsInOrder : List WireGroup :=
  [.S1_lo, .S1_hi, .S1_ca, .S1_is, .S1_cb, .S1_out,
   .S2_lo, .S2_hi, .S2_ca, .S2_is, .S2_cb, .S2_out]

def allWires : List Wire :=
  groupsInOrder.flatMap (fun grp => (List.finRange 64).map (fun i => wire grp i))

def outputWires : List Wire :=
  (List.finRange 64).map (fun i => wire .S1_out i) ++
  (List.finRange 64).map (fun i => wire .S2_out i)

def gateLhsWires : List Wire := CutsetCircuit.map Gate.lhs
def guessInputWires : List Wire := guessPins.map GuessPin.wire

theorem allWires_length : allWires.length = 768 := by native_decide
theorem allWires_nodup : allWires.Nodup := by native_decide

/-- Every wire is either an output input, a guessed input, or a gate output. -/
theorem allWires_census :
    allWires.length = 768 ∧
    (outputWires ++ guessInputWires ++ gateLhsWires).length = 768 ∧
    (outputWires ++ guessInputWires ++ gateLhsWires).all
      (fun w => allWires.contains w) = true := by native_decide

/-- The three input/definition classes are pairwise disjoint. -/
theorem input_classes_disjoint :
    outputWires.all (fun w => !(guessInputWires.contains w) && !(gateLhsWires.contains w)) = true ∧
    guessInputWires.all (fun w => !(gateLhsWires.contains w)) = true := by native_decide

/-- Reads of one gate RHS. -/
def GateOp.reads : GateOp → List Wire
  | .xor xs => xs
  | .maj x y z => [x, y, z]
  | .band x y => [x, y]
  | .copy x => [x]

/-- A wire is an externally fixed input iff it is an output wire or a guess pin. -/
def isExternalInput (w : Wire) : Bool :=
  match w.1 with
  | .S1_out => true
  | .S2_out => true
  | _ => guessInputWires.contains w

/-- All reads are from fixed inputs, earlier guesses, or earlier gate outputs. -/
def topoOK : Bool :=
  let rec go (defined : List Wire) : List Gate → Bool
    | [] => true
    | g :: gs =>
        (g.op.reads.all (fun w => isExternalInput w || defined.contains w)) &&
        go (g.lhs :: defined) gs
  go guessInputWires CutsetCircuit

theorem cutset_topological : topoOK = true := by native_decide

end XSinV
