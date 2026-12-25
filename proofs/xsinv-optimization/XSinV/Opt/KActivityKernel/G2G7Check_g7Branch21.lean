import XSinV.Opt.KActivityKernel.G2G7BranchDataList

/-! Per-branch kernel checks for g7Branch21 -/

namespace XSinV.Opt.KActivityKernel.G2G7

open XSinV

set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000

theorem g7Branch21_cond_0 :
    condOK g7Branch21.delta g7Branch21.ass { gate := 61, refs := [.gate 19, .ass 9] } = true := by decide
theorem g7Branch21_cond_1 :
    condOK g7Branch21.delta g7Branch21.ass { gate := 64, refs := [.ass 0, .ass 9] } = true := by decide
theorem g7Branch21_cond_2 :
    condOK g7Branch21.delta g7Branch21.ass { gate := 69, refs := [.gate 66, .ass 10] } = true := by decide
theorem g7Branch21_cond_3 :
    condOK g7Branch21.delta g7Branch21.ass { gate := 135, refs := [.ass 2, .ass 10] } = true := by decide
theorem g7Branch21_cond_4 :
    condOK g7Branch21.delta g7Branch21.ass { gate := 142, refs := [.gate 137, .ass 11] } = true := by decide
theorem g7Branch21_cond_5 :
    condOK g7Branch21.delta g7Branch21.ass { gate := 177, refs := [.gate 143, .ass 12] } = true := by decide
theorem g7Branch21_cond_6 :
    condOK g7Branch21.delta g7Branch21.ass { gate := 185, refs := [.ass 3, .ass 11] } = true := by decide
theorem g7Branch21_cond_7 :
    condOK g7Branch21.delta g7Branch21.ass { gate := 189, refs := [.ass 4, .ass 12] } = true := by decide
theorem g7Branch21_cond_8 :
    condOK g7Branch21.delta g7Branch21.ass { gate := 196, refs := [.gate 191, .ass 13] } = true := by decide
theorem g7Branch21_cond_9 :
    condOK g7Branch21.delta g7Branch21.ass { gate := 197, refs := [.ass 5, .ass 13] } = true := by decide
theorem g7Branch21_cond_10 :
    condOK g7Branch21.delta g7Branch21.ass { gate := 199, refs := [.ass 6, .ass 14] } = true := by decide
theorem g7Branch21_cond_11 :
    condOK g7Branch21.delta g7Branch21.ass { gate := 201, refs := [.ass 7, .ass 15] } = true := by decide
theorem g7Branch21_cond_12 :
    condOK g7Branch21.delta g7Branch21.ass { gate := 203, refs := [.ass 8, .ass 16] } = true := by decide
theorem g7Branch21_cond_13 :
    condOK g7Branch21.delta g7Branch21.ass { gate := 265, refs := [.gate 236, .ass 14] } = true := by decide
theorem g7Branch21_cond_14 :
    condOK g7Branch21.delta g7Branch21.ass { gate := 334, refs := [.gate 272, .ass 15] } = true := by decide
theorem g7Branch21_cond_15 :
    condOK g7Branch21.delta g7Branch21.ass { gate := 377, refs := [.gate 352, .gate 353, .ass 16] } = true := by decide

theorem g7Branch21_condsOK : branchCondsOK g7Branch21 = true := by
  unfold branchCondsOK
  rw [List.all_eq_true]
  intro gc hgc
  simp [g7Branch21] at hgc
  rcases hgc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g7Branch21_cond_0
  · exact g7Branch21_cond_1
  · exact g7Branch21_cond_2
  · exact g7Branch21_cond_3
  · exact g7Branch21_cond_4
  · exact g7Branch21_cond_5
  · exact g7Branch21_cond_6
  · exact g7Branch21_cond_7
  · exact g7Branch21_cond_8
  · exact g7Branch21_cond_9
  · exact g7Branch21_cond_10
  · exact g7Branch21_cond_11
  · exact g7Branch21_cond_12
  · exact g7Branch21_cond_13
  · exact g7Branch21_cond_14
  · exact g7Branch21_cond_15
theorem g7Branch21_rangeOK : branchRangeOK g7Branch21 = true := by decide
theorem g7Branch21_stateOK : stateDeltaOK g7Branch21.delta = true := by decide
theorem g7Branch21_branchOK : branchOK g7Branch21 = true := by
  unfold branchOK
  rw [g7Branch21_condsOK, g7Branch21_rangeOK, g7Branch21_stateOK]
  rfl

end XSinV.Opt.KActivityKernel.G2G7
