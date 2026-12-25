import XSinV.Opt.KActivityKernel.G2G7BranchDataList

/-! Per-branch kernel checks for g2Branch16 -/

namespace XSinV.Opt.KActivityKernel.G2G7

open XSinV

set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000

theorem g2Branch16_cond_0 :
    condOK g2Branch16.delta g2Branch16.ass { gate := 61, refs := [.gate 19, .ass 4] } = true := by decide
theorem g2Branch16_cond_1 :
    condOK g2Branch16.delta g2Branch16.ass { gate := 64, refs := [.ass 0, .ass 4] } = true := by decide
theorem g2Branch16_cond_2 :
    condOK g2Branch16.delta g2Branch16.ass { gate := 69, refs := [.gate 66, .ass 5] } = true := by decide
theorem g2Branch16_cond_3 :
    condOK g2Branch16.delta g2Branch16.ass { gate := 135, refs := [.ass 2, .ass 5] } = true := by decide
theorem g2Branch16_cond_4 :
    condOK g2Branch16.delta g2Branch16.ass { gate := 142, refs := [.gate 137, .ass 6] } = true := by decide
theorem g2Branch16_cond_5 :
    condOK g2Branch16.delta g2Branch16.ass { gate := 185, refs := [.ass 3, .ass 6] } = true := by decide

theorem g2Branch16_condsOK : branchCondsOK g2Branch16 = true := by
  unfold branchCondsOK
  rw [List.all_eq_true]
  intro gc hgc
  simp [g2Branch16] at hgc
  rcases hgc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact g2Branch16_cond_0
  · exact g2Branch16_cond_1
  · exact g2Branch16_cond_2
  · exact g2Branch16_cond_3
  · exact g2Branch16_cond_4
  · exact g2Branch16_cond_5
theorem g2Branch16_rangeOK : branchRangeOK g2Branch16 = true := by decide
theorem g2Branch16_stateOK : stateDeltaOK g2Branch16.delta = true := by decide
theorem g2Branch16_branchOK : branchOK g2Branch16 = true := by
  unfold branchOK
  rw [g2Branch16_condsOK, g2Branch16_rangeOK, g2Branch16_stateOK]
  rfl

end XSinV.Opt.KActivityKernel.G2G7
