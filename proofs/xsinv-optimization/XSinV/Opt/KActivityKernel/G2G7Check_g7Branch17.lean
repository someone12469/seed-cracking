import XSinV.Opt.KActivityKernel.G2G7BranchDataList

/-! Per-branch kernel checks for g7Branch17 -/

namespace XSinV.Opt.KActivityKernel.G2G7

open XSinV

set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000

theorem g7Branch17_cond_0 :
    condOK g7Branch17.delta g7Branch17.ass { gate := 61, refs := [.gate 19, .ass 5] } = true := by decide
theorem g7Branch17_cond_1 :
    condOK g7Branch17.delta g7Branch17.ass { gate := 64, refs := [.ass 0, .ass 5] } = true := by decide
theorem g7Branch17_cond_2 :
    condOK g7Branch17.delta g7Branch17.ass { gate := 69, refs := [.gate 66, .ass 6] } = true := by decide
theorem g7Branch17_cond_3 :
    condOK g7Branch17.delta g7Branch17.ass { gate := 135, refs := [.ass 2, .ass 6] } = true := by decide
theorem g7Branch17_cond_4 :
    condOK g7Branch17.delta g7Branch17.ass { gate := 142, refs := [.gate 137, .ass 7] } = true := by decide
theorem g7Branch17_cond_5 :
    condOK g7Branch17.delta g7Branch17.ass { gate := 177, refs := [.gate 143, .ass 8] } = true := by decide
theorem g7Branch17_cond_6 :
    condOK g7Branch17.delta g7Branch17.ass { gate := 185, refs := [.ass 3, .ass 7] } = true := by decide
theorem g7Branch17_cond_7 :
    condOK g7Branch17.delta g7Branch17.ass { gate := 189, refs := [.ass 4, .ass 8] } = true := by decide

theorem g7Branch17_condsOK : branchCondsOK g7Branch17 = true := by
  unfold branchCondsOK
  rw [List.all_eq_true]
  intro gc hgc
  simp [g7Branch17] at hgc
  rcases hgc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g7Branch17_cond_0
  · exact g7Branch17_cond_1
  · exact g7Branch17_cond_2
  · exact g7Branch17_cond_3
  · exact g7Branch17_cond_4
  · exact g7Branch17_cond_5
  · exact g7Branch17_cond_6
  · exact g7Branch17_cond_7
theorem g7Branch17_rangeOK : branchRangeOK g7Branch17 = true := by decide
theorem g7Branch17_stateOK : stateDeltaOK g7Branch17.delta = true := by decide
theorem g7Branch17_branchOK : branchOK g7Branch17 = true := by
  unfold branchOK
  rw [g7Branch17_condsOK, g7Branch17_rangeOK, g7Branch17_stateOK]
  rfl

end XSinV.Opt.KActivityKernel.G2G7
