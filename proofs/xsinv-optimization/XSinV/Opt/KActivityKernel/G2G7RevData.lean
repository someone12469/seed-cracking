import XSinV.Opt.KActivityKernel.G1BranchSem

/-!
# Reverse difference certificate: G2/G7 imply q4 = 1

Each atom gets the 296 assumptions: 128 S1-state difference zeros (the `G`
hypothesis), 128 output-difference zeros, and 40 pin differences equal to the
atom mask.  The GF(2) supports below derive seven difference facts.
-/

namespace XSinV.Opt.KActivityKernel.G2G7

open XSinV

set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000

def g2g7RevStateAss : List LinEq :=
  ((List.finRange 64).map (fun i => { row := bitOfWire (wire .S1_lo i), cons := false })) ++
  ((List.finRange 64).map (fun i => { row := bitOfWire (wire .S1_hi i), cons := false }))

def g2g7RevOutAss : List LinEq :=
  ((List.finRange 64).map (fun i => { row := bitOfWire (wire .S1_out i), cons := false })) ++
  ((List.finRange 64).map (fun i => { row := bitOfWire (wire .S2_out i), cons := false }))

def g2g7RevPinAss (a : Fin 10) : List LinEq :=
  guessPins.map (fun p => { row := bitOfWire p.wire, cons := (atom a).getLsbD p.bit.val })

def g2g7RevAss (a : Fin 10) : List LinEq :=
  g2g7RevStateAss ++ g2g7RevOutAss ++ g2g7RevPinAss a


theorem g2Rev_ca14_1 :
    refsOK CutsetCircuit (g2g7RevAss 2) [.ass 290] (bitOfWire (wire .S2_ca 14)) true = true := by decide

theorem g2Rev_is15_1 :
    refsOK CutsetCircuit (g2g7RevAss 2) [.gate 2, .gate 19, .gate 20, .gate 74, .ass 15, .ass 30, .ass 51, .ass 79, .ass 115, .ass 290] (bitOfWire (wire .S2_is 15)) true = true := by decide

theorem g2Rev_cb31_1 :
    refsOK CutsetCircuit (g2g7RevAss 2) [.gate 2, .gate 12, .gate 18, .gate 19, .gate 20, .gate 45, .gate 74, .gate 307, .gate 368, .ass 11, .ass 15, .ass 30, .ass 32, .ass 47, .ass 51, .ass 75, .ass 79, .ass 96, .ass 115, .ass 224, .ass 290] (bitOfWire (wire .S2_cb 31)) true = true := by decide

theorem g2Rev_lo15_0 :
    refsOK CutsetCircuit (g2g7RevAss 2) [.gate 2, .gate 74, .ass 15, .ass 30, .ass 79] (bitOfWire (wire .S2_lo 15)) false = true := by decide

theorem g2Rev_hi15_0 :
    refsOK CutsetCircuit (g2g7RevAss 2) [.gate 20, .ass 51, .ass 115] (bitOfWire (wire .S2_hi 15)) false = true := by decide

theorem g2Rev_lo32_0 :
    refsOK CutsetCircuit (g2g7RevAss 2) [.gate 12, .gate 45, .gate 307, .gate 368, .ass 11, .ass 32, .ass 47, .ass 75, .ass 96] (bitOfWire (wire .S2_lo 32)) false = true := by decide

theorem g2Rev_ca15_eq_cb32 :
    refsOK CutsetCircuit (g2g7RevAss 2) [.gate 65, .gate 66, .gate 67, .gate 79, .gate 83, .gate 102, .gate 109, .gate 461, .ass 12, .ass 16, .ass 31, .ass 33, .ass 48, .ass 52, .ass 76, .ass 80, .ass 97, .ass 116, .ass 225] (bitOfWire (wire .S2_ca 15) ^^^ bitOfWire (wire .S2_cb 32)) false = true := by decide

theorem g7Rev_ca14_1 :
    refsOK CutsetCircuit (g2g7RevAss 7) [.ass 290] (bitOfWire (wire .S2_ca 14)) true = true := by decide

theorem g7Rev_is15_1 :
    refsOK CutsetCircuit (g2g7RevAss 7) [.gate 2, .gate 19, .gate 20, .gate 74, .ass 15, .ass 30, .ass 51, .ass 79, .ass 115, .ass 290] (bitOfWire (wire .S2_is 15)) true = true := by decide

theorem g7Rev_cb31_1 :
    refsOK CutsetCircuit (g2g7RevAss 7) [.gate 2, .gate 12, .gate 18, .gate 19, .gate 20, .gate 45, .gate 74, .gate 307, .gate 368, .ass 11, .ass 15, .ass 30, .ass 32, .ass 47, .ass 51, .ass 75, .ass 79, .ass 96, .ass 115, .ass 224, .ass 290] (bitOfWire (wire .S2_cb 31)) true = true := by decide

theorem g7Rev_lo15_0 :
    refsOK CutsetCircuit (g2g7RevAss 7) [.gate 2, .gate 74, .ass 15, .ass 30, .ass 79] (bitOfWire (wire .S2_lo 15)) false = true := by decide

theorem g7Rev_hi15_0 :
    refsOK CutsetCircuit (g2g7RevAss 7) [.gate 20, .ass 51, .ass 115] (bitOfWire (wire .S2_hi 15)) false = true := by decide

theorem g7Rev_lo32_0 :
    refsOK CutsetCircuit (g2g7RevAss 7) [.gate 12, .gate 45, .gate 307, .gate 368, .ass 11, .ass 32, .ass 47, .ass 75, .ass 96] (bitOfWire (wire .S2_lo 32)) false = true := by decide

theorem g7Rev_ca15_eq_cb32 :
    refsOK CutsetCircuit (g2g7RevAss 7) [.gate 65, .gate 66, .gate 67, .gate 79, .gate 83, .gate 102, .gate 109, .gate 461, .ass 12, .ass 16, .ass 31, .ass 33, .ass 48, .ass 52, .ass 76, .ass 80, .ass 97, .ass 116, .ass 225] (bitOfWire (wire .S2_ca 15) ^^^ bitOfWire (wire .S2_cb 32)) false = true := by decide

end XSinV.Opt.KActivityKernel.G2G7
