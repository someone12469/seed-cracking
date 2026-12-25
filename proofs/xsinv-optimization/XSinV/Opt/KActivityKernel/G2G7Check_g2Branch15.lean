import XSinV.Opt.KActivityKernel.G2G7BranchDataList

/-! Per-branch kernel checks for g2Branch15 -/

namespace XSinV.Opt.KActivityKernel.G2G7

open XSinV

set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000

theorem g2Branch15_cond_0 :
    condOK g2Branch15.delta g2Branch15.ass { gate := 61, refs := [.gate 19, .ass 3] } = true := by decide
theorem g2Branch15_cond_1 :
    condOK g2Branch15.delta g2Branch15.ass { gate := 64, refs := [.ass 0, .ass 3] } = true := by decide
theorem g2Branch15_cond_2 :
    condOK g2Branch15.delta g2Branch15.ass { gate := 69, refs := [.gate 66, .ass 4] } = true := by decide
theorem g2Branch15_cond_3 :
    condOK g2Branch15.delta g2Branch15.ass { gate := 135, refs := [.ass 2, .ass 4] } = true := by decide

theorem g2Branch15_condsOK : branchCondsOK g2Branch15 = true := by
  unfold branchCondsOK
  rw [List.all_eq_true]
  intro gc hgc
  simp [g2Branch15] at hgc
  rcases hgc with rfl | rfl | rfl | rfl
  · exact g2Branch15_cond_0
  · exact g2Branch15_cond_1
  · exact g2Branch15_cond_2
  · exact g2Branch15_cond_3
theorem g2Branch15_rangeOK : branchRangeOK g2Branch15 = true := by decide
theorem g2Branch15_stateOK : stateDeltaOK g2Branch15.delta = true := by decide
theorem g2Branch15_branchOK : branchOK g2Branch15 = true := by
  unfold branchOK
  rw [g2Branch15_condsOK, g2Branch15_rangeOK, g2Branch15_stateOK]
  rfl

end XSinV.Opt.KActivityKernel.G2G7
