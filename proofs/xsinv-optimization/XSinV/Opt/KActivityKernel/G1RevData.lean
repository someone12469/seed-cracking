import XSinV.Opt.KActivityKernel.G1BranchSem

/-!
# Atom-1 reverse-direction (G1 => F1) difference certificate data

The assumptions are the actual difference vector facts at `v` and
`v' = evalCircuit o (g ^^^ atom 1)`, grouped as 128 state equalities (the G1
hypothesis), 128 zero output differences, and 40 guess-pin differences.  The
supports below are checked by kernel `decide` in this file. -/

namespace XSinV.Opt.KActivityKernel

set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000

def g1RevStateAss : List LinEq :=
  ((List.finRange 64).map (fun i => { row := bitOfWire (wire .S1_lo i), cons := false })) ++
  ((List.finRange 64).map (fun i => { row := bitOfWire (wire .S1_hi i), cons := false }))

def g1RevOutAss : List LinEq :=
  ((List.finRange 64).map (fun i => { row := bitOfWire (wire .S1_out i), cons := false })) ++
  ((List.finRange 64).map (fun i => { row := bitOfWire (wire .S2_out i), cons := false }))

def g1RevPinAss : List LinEq :=
  guessPins.map (fun p => { row := bitOfWire p.wire, cons := (atom 1).getLsbD p.bit.val })

def g1RevAss : List LinEq := g1RevStateAss ++ g1RevOutAss ++ g1RevPinAss

theorem g1RevAss_length : g1RevAss.length = 296 := by decide

theorem g1RevOK_cb30 :
    refsOK CutsetCircuit g1RevAss [.gate 39, .ass 31, .ass 159, .ass 287] ((bitOfWire (wire .S1_cb 30))) true = true := by decide

theorem g1RevOK_cb31 :
    refsOK CutsetCircuit g1RevAss [.gate 9, .gate 44, .gate 74, .ass 15, .ass 32, .ass 79, .ass 160, .ass 279] ((bitOfWire (wire .S1_cb 31))) true = true := by decide

theorem g1RevOK_cb29 :
    refsOK CutsetCircuit g1RevAss [.gate 10, .gate 14, .gate 329, .gate 494, .ass 13, .ass 30, .ass 77, .ass 158, .ass 280] ((bitOfWire (wire .S1_cb 29))) true = true := by decide

theorem g1RevOK_is13 :
    refsOK CutsetCircuit g1RevAss [.gate 10, .gate 329, .gate 494, .ass 13, .ass 77, .ass 280] ((bitOfWire (wire .S1_is 13))) true = true := by decide

theorem g1RevOK_is14 :
    refsOK CutsetCircuit g1RevAss [.ass 287] ((bitOfWire (wire .S1_is 14))) true = true := by decide

theorem g1RevOK_is15 :
    refsOK CutsetCircuit g1RevAss [.gate 9, .gate 74, .ass 15, .ass 79, .ass 279] ((bitOfWire (wire .S1_is 15))) true = true := by decide

theorem g1RevOK_ca14 :
    refsOK CutsetCircuit g1RevAss [.ass 279] ((bitOfWire (wire .S1_ca 14))) true = true := by decide

theorem g1RevOK_ca15cb32 :
    refsOK CutsetCircuit g1RevAss [.gate 77, .gate 78, .gate 109, .ass 16, .ass 33, .ass 80, .ass 161] ((bitOfWire (wire .S1_ca 15)) ^^^ (bitOfWire (wire .S1_cb 32))) false = true := by decide

theorem g1RevOK_lo30 :
    refsOK CutsetCircuit g1RevAss [.ass 30] ((bitOfWire (wire .S1_lo 30))) false = true := by decide

theorem g1RevOK_lo31 :
    refsOK CutsetCircuit g1RevAss [.ass 31] ((bitOfWire (wire .S1_lo 31))) false = true := by decide

theorem g1RevOK_lo32 :
    refsOK CutsetCircuit g1RevAss [.ass 32] ((bitOfWire (wire .S1_lo 32))) false = true := by decide

theorem g1RevOK_lo15 :
    refsOK CutsetCircuit g1RevAss [.ass 15] ((bitOfWire (wire .S1_lo 15))) false = true := by decide

theorem g1RevOK_hi15 :
    refsOK CutsetCircuit g1RevAss [.ass 79] ((bitOfWire (wire .S1_hi 15))) false = true := by decide

theorem g1RevOK_T14 :
    refsOK CutsetCircuit [] [.gate 9, .gate 74] ((bitOfWire (wire .S1_ca 14)) ^^^ (bitOfWire (wire .S1_is 15)) ^^^ (bitOfWire (wire .S1_lo 15)) ^^^ (bitOfWire (wire .S1_hi 15))) false = true := by decide

end XSinV.Opt.KActivityKernel
