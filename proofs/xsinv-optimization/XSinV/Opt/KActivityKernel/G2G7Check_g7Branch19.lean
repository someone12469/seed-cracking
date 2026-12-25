import XSinV.Opt.KActivityKernel.G2G7BranchDataList

/-! Per-branch kernel checks for g7Branch19 -/

namespace XSinV.Opt.KActivityKernel.G2G7

open XSinV

set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000

theorem g7Branch19_cond_0 :
    condOK g7Branch19.delta g7Branch19.ass { gate := 61, refs := [.gate 19, .ass 7] } = true := by decide
theorem g7Branch19_cond_1 :
    condOK g7Branch19.delta g7Branch19.ass { gate := 64, refs := [.ass 0, .ass 7] } = true := by decide
theorem g7Branch19_cond_2 :
    condOK g7Branch19.delta g7Branch19.ass { gate := 69, refs := [.gate 66, .ass 8] } = true := by decide
theorem g7Branch19_cond_3 :
    condOK g7Branch19.delta g7Branch19.ass { gate := 135, refs := [.ass 2, .ass 8] } = true := by decide
theorem g7Branch19_cond_4 :
    condOK g7Branch19.delta g7Branch19.ass { gate := 142, refs := [.gate 137, .ass 9] } = true := by decide
theorem g7Branch19_cond_5 :
    condOK g7Branch19.delta g7Branch19.ass { gate := 177, refs := [.gate 143, .ass 10] } = true := by decide
theorem g7Branch19_cond_6 :
    condOK g7Branch19.delta g7Branch19.ass { gate := 185, refs := [.ass 3, .ass 9] } = true := by decide
theorem g7Branch19_cond_7 :
    condOK g7Branch19.delta g7Branch19.ass { gate := 189, refs := [.ass 4, .ass 10] } = true := by decide
theorem g7Branch19_cond_8 :
    condOK g7Branch19.delta g7Branch19.ass { gate := 196, refs := [.gate 191, .ass 11] } = true := by decide
theorem g7Branch19_cond_9 :
    condOK g7Branch19.delta g7Branch19.ass { gate := 197, refs := [.ass 5, .ass 11] } = true := by decide
theorem g7Branch19_cond_10 :
    condOK g7Branch19.delta g7Branch19.ass { gate := 199, refs := [.ass 6, .ass 12] } = true := by decide
theorem g7Branch19_cond_11 :
    condOK g7Branch19.delta g7Branch19.ass { gate := 265, refs := [.gate 236, .ass 12] } = true := by decide

theorem g7Branch19_condsOK : branchCondsOK g7Branch19 = true := by
  unfold branchCondsOK
  rw [List.all_eq_true]
  intro gc hgc
  simp [g7Branch19] at hgc
  rcases hgc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g7Branch19_cond_0
  · exact g7Branch19_cond_1
  · exact g7Branch19_cond_2
  · exact g7Branch19_cond_3
  · exact g7Branch19_cond_4
  · exact g7Branch19_cond_5
  · exact g7Branch19_cond_6
  · exact g7Branch19_cond_7
  · exact g7Branch19_cond_8
  · exact g7Branch19_cond_9
  · exact g7Branch19_cond_10
  · exact g7Branch19_cond_11
theorem g7Branch19_rangeOK : branchRangeOK g7Branch19 = true := by decide
theorem g7Branch19_stateOK : stateDeltaOK g7Branch19.delta = true := by decide
theorem g7Branch19_branchOK : branchOK g7Branch19 = true := by
  unfold branchOK
  rw [g7Branch19_condsOK, g7Branch19_rangeOK, g7Branch19_stateOK]
  rfl

end XSinV.Opt.KActivityKernel.G2G7
