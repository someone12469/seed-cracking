import XSinV.Opt.KActivityKernel.G2G7BranchDataList

/-! Per-branch kernel checks for g2Branch14 -/

namespace XSinV.Opt.KActivityKernel.G2G7

open XSinV

set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000

theorem g2Branch14_cond_0 :
    condOK g2Branch14.delta g2Branch14.ass { gate := 61, refs := [.gate 19, .ass 2] } = true := by decide
theorem g2Branch14_cond_1 :
    condOK g2Branch14.delta g2Branch14.ass { gate := 64, refs := [.ass 0, .ass 2] } = true := by decide

theorem g2Branch14_condsOK : branchCondsOK g2Branch14 = true := by
  unfold branchCondsOK
  rw [List.all_eq_true]
  intro gc hgc
  simp [g2Branch14] at hgc
  rcases hgc with rfl | rfl
  · exact g2Branch14_cond_0
  · exact g2Branch14_cond_1
theorem g2Branch14_rangeOK : branchRangeOK g2Branch14 = true := by decide
theorem g2Branch14_stateOK : stateDeltaOK g2Branch14.delta = true := by decide
theorem g2Branch14_branchOK : branchOK g2Branch14 = true := by
  unfold branchOK
  rw [g2Branch14_condsOK, g2Branch14_rangeOK, g2Branch14_stateOK]
  rfl

end XSinV.Opt.KActivityKernel.G2G7
