import XSinV.Opt.KActivityKernel.G1BranchSem

/-! # Gate-support certificates for the atom-1 T identities -/

namespace XSinV.Opt.KActivityKernel

set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000

theorem g1Tlin14_check : checkGates CutsetCircuit (bitOfWire (wire .S1_ca 14) ^^^ bitOfWire (wire .S1_is 15) ^^^ bitOfWire (wire .S1_lo 15) ^^^ bitOfWire (wire .S1_hi 15)) [9, 74] = true := by decide

theorem g1Tlin15_check : checkGates CutsetCircuit (bitOfWire (wire .S1_ca 15) ^^^ bitOfWire (wire .S1_is 16) ^^^ bitOfWire (wire .S1_lo 16) ^^^ bitOfWire (wire .S1_hi 16)) [77, 109] = true := by decide

theorem g1Tlin16_check : checkGates CutsetCircuit (bitOfWire (wire .S1_ca 16) ^^^ bitOfWire (wire .S1_is 17) ^^^ bitOfWire (wire .S1_lo 17) ^^^ bitOfWire (wire .S1_hi 17)) [112, 119] = true := by decide

theorem g1Tlin17_check : checkGates CutsetCircuit (bitOfWire (wire .S1_ca 17) ^^^ bitOfWire (wire .S1_is 18) ^^^ bitOfWire (wire .S1_lo 18) ^^^ bitOfWire (wire .S1_hi 18)) [145, 146] = true := by decide

theorem g1Tlin18_check : checkGates CutsetCircuit (bitOfWire (wire .S1_ca 18) ^^^ bitOfWire (wire .S1_is 19) ^^^ bitOfWire (wire .S1_lo 19) ^^^ bitOfWire (wire .S1_hi 19)) [165, 166] = true := by decide

theorem g1Tlin19_check : checkGates CutsetCircuit (bitOfWire (wire .S1_ca 19) ^^^ bitOfWire (wire .S1_is 20) ^^^ bitOfWire (wire .S1_lo 20) ^^^ bitOfWire (wire .S1_hi 20)) [238, 240] = true := by decide

theorem g1Tlin20_check : checkGates CutsetCircuit (bitOfWire (wire .S1_ca 20) ^^^ bitOfWire (wire .S1_is 21) ^^^ bitOfWire (wire .S1_lo 21) ^^^ bitOfWire (wire .S1_hi 21)) [274, 276] = true := by decide

theorem g1Tlin21_check : checkGates CutsetCircuit (bitOfWire (wire .S1_ca 21) ^^^ bitOfWire (wire .S1_is 22) ^^^ bitOfWire (wire .S1_lo 22) ^^^ bitOfWire (wire .S1_hi 22)) [355, 356] = true := by decide

theorem g1Tlin22_check : checkGates CutsetCircuit (bitOfWire (wire .S1_ca 22) ^^^ bitOfWire (wire .S1_is 23) ^^^ bitOfWire (wire .S1_lo 23) ^^^ bitOfWire (wire .S1_hi 23)) [380, 381] = true := by decide

theorem g1Tlin23_check : checkGates CutsetCircuit (bitOfWire (wire .S1_ca 23) ^^^ bitOfWire (wire .S1_is 24) ^^^ bitOfWire (wire .S1_lo 24) ^^^ bitOfWire (wire .S1_hi 24)) [393, 394] = true := by decide

theorem g1Tlin24_check : checkGates CutsetCircuit (bitOfWire (wire .S1_ca 24) ^^^ bitOfWire (wire .S1_is 25) ^^^ bitOfWire (wire .S1_lo 25) ^^^ bitOfWire (wire .S1_hi 25)) [401, 402] = true := by decide

theorem g1Tlin25_check : checkGates CutsetCircuit (bitOfWire (wire .S1_ca 25) ^^^ bitOfWire (wire .S1_is 26) ^^^ bitOfWire (wire .S1_lo 26) ^^^ bitOfWire (wire .S1_hi 26)) [409, 410] = true := by decide

theorem g1Tlin26_check : checkGates CutsetCircuit (bitOfWire (wire .S1_ca 26) ^^^ bitOfWire (wire .S1_is 27) ^^^ bitOfWire (wire .S1_lo 27) ^^^ bitOfWire (wire .S1_hi 27)) [417, 418] = true := by decide

theorem g1Tlin27_check : checkGates CutsetCircuit (bitOfWire (wire .S1_ca 27) ^^^ bitOfWire (wire .S1_is 28) ^^^ bitOfWire (wire .S1_lo 28) ^^^ bitOfWire (wire .S1_hi 28)) [426, 427] = true := by decide

theorem g1Tlin (v : Valuation) (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v) (k : Nat)
    (hk14 : 14 ≤ k) (hk27 : k < 28) :
    wireParity v (bitOfWire (wire .S1_ca ⟨k, by omega⟩) ^^^
      bitOfWire (wire .S1_is ⟨k + 1, by omega⟩) ^^^
      bitOfWire (wire .S1_lo ⟨k + 1, by omega⟩) ^^^
      bitOfWire (wire .S1_hi ⟨k + 1, by omega⟩)) = false := by
  have hk : k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkGates_sound g1Tlin14_check (fun i g r hg hr _ => 
      wireParity_linearRow_of_sat (hv g (List.mem_of_getElem? hg)) hr)
  · exact checkGates_sound g1Tlin15_check (fun i g r hg hr _ => 
      wireParity_linearRow_of_sat (hv g (List.mem_of_getElem? hg)) hr)
  · exact checkGates_sound g1Tlin16_check (fun i g r hg hr _ => 
      wireParity_linearRow_of_sat (hv g (List.mem_of_getElem? hg)) hr)
  · exact checkGates_sound g1Tlin17_check (fun i g r hg hr _ => 
      wireParity_linearRow_of_sat (hv g (List.mem_of_getElem? hg)) hr)
  · exact checkGates_sound g1Tlin18_check (fun i g r hg hr _ => 
      wireParity_linearRow_of_sat (hv g (List.mem_of_getElem? hg)) hr)
  · exact checkGates_sound g1Tlin19_check (fun i g r hg hr _ => 
      wireParity_linearRow_of_sat (hv g (List.mem_of_getElem? hg)) hr)
  · exact checkGates_sound g1Tlin20_check (fun i g r hg hr _ => 
      wireParity_linearRow_of_sat (hv g (List.mem_of_getElem? hg)) hr)
  · exact checkGates_sound g1Tlin21_check (fun i g r hg hr _ => 
      wireParity_linearRow_of_sat (hv g (List.mem_of_getElem? hg)) hr)
  · exact checkGates_sound g1Tlin22_check (fun i g r hg hr _ => 
      wireParity_linearRow_of_sat (hv g (List.mem_of_getElem? hg)) hr)
  · exact checkGates_sound g1Tlin23_check (fun i g r hg hr _ => 
      wireParity_linearRow_of_sat (hv g (List.mem_of_getElem? hg)) hr)
  · exact checkGates_sound g1Tlin24_check (fun i g r hg hr _ => 
      wireParity_linearRow_of_sat (hv g (List.mem_of_getElem? hg)) hr)
  · exact checkGates_sound g1Tlin25_check (fun i g r hg hr _ => 
      wireParity_linearRow_of_sat (hv g (List.mem_of_getElem? hg)) hr)
  · exact checkGates_sound g1Tlin26_check (fun i g r hg hr _ => 
      wireParity_linearRow_of_sat (hv g (List.mem_of_getElem? hg)) hr)
  · exact checkGates_sound g1Tlin27_check (fun i g r hg hr _ => 
      wireParity_linearRow_of_sat (hv g (List.mem_of_getElem? hg)) hr)

end XSinV.Opt.KActivityKernel
