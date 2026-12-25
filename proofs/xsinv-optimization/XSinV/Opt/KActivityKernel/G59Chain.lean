import XSinV.Opt.KActivityKernel.G59Closure
import XSinV.Opt.KActivityKernel.A4ExactKernel
import XSinV.Opt.KActivityKernel.Reduce

/-!
# Structural chain facts for atoms 5 and 9

This is the small kernel-only toolkit used by `G5G9ExactKernel.lean`:
linear carry identities (checked by `checkGates` certificates), the chain
majority gate membership facts, and elementary majority-derivative lemmas.
-/

namespace XSinV.Opt.KActivityKernel

open XSinV

set_option maxRecDepth 1000000

/-- Read bit `i` of a wire group, wrapping the index modulo 64. -/
def g59Bit (v : Valuation) (grp : WireGroup) (i : Nat) : Bool :=
  v (wire grp ⟨i % 64, Nat.mod_lt _ (by decide)⟩)

/-- Baseline carry-advance bit `T_k = S1_ca[k] xor S1_is[k+1]`. -/
def Tval (v : Valuation) (k : Nat) : Bool :=
  g59Bit v .S1_ca k ^^ g59Bit v .S1_is (k + 1)

/-- Baseline paired invariant `I_k = S1_ca[k] xor S1_cb[k+17]`. -/
def Ival (v : Valuation) (k : Nat) : Bool :=
  g59Bit v .S1_ca k ^^ g59Bit v .S1_cb (k + 17)

/-- The XOR row of a list of wire variables. -/
def g59BitList (ws : List Wire) : BitVec 768 :=
  ws.foldl (fun m w => m ^^^ bitOfWire w) 0#768

theorem wireParity_g59BitList (v : Valuation) (ws : List Wire) :
    wireParity v (g59BitList ws) = XSinV.GF2.xorFold (fun w => v w) ws := by
  unfold g59BitList
  rw [wireParity_bitsRow]
  rw [XSinV.GF2.foldl_xor]
  simp

theorem g59_checkGates_wireParity {v : Valuation}
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    {target : BitVec 768} {idxs : List Nat}
    (hc : checkGates CutsetCircuit target idxs = true) :
    wireParity v target = false := by
  apply checkGates_sound hc
  intro i g r hg hr _
  exact wireParity_linearRow_of_sat (hv g (List.mem_of_getElem? hg)) hr

theorem g59_xor_identity_of_checkGates (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    {ws : List Wire} {idxs : List Nat}
    (hc : checkGates CutsetCircuit (g59BitList ws) idxs = true) :
    XSinV.GF2.xorFold (fun w => v w) ws = false := by
  have h := g59_checkGates_wireParity hv hc
  rwa [wireParity_g59BitList] at h

theorem xor4_false_eq {a b c d : Bool}
    (h : (a ^^ b ^^ c ^^ d) = false) : (a ^^ b) = (c ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem xor4_false_eq' {a b c d : Bool}
    (h : (a ^^ (b ^^ (c ^^ d))) = false) : (a ^^ b) = (c ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem bool_eq_of_xor4_false {a b c d : Bool}
    (h : (a ^^ b ^^ c ^^ d) = false) : a = (b ^^ (c ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-! ## The sixteen linear identities `S1_lo[k+1] xor S1_hi[k+1] = T_k` -/

theorem T29_xor (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    (v (wire .S1_lo 30) ^^ v (wire .S1_hi 30)) =
      (v (wire .S1_ca 29) ^^ v (wire .S1_is 30)) := by
  have hc : checkGates CutsetCircuit
      (g59BitList [wire .S1_lo 30, wire .S1_hi 30, wire .S1_ca 29, wire .S1_is 30])
      [4, 8] = true := by decide
  have h := g59_xor_identity_of_checkGates v hv hc
  exact xor4_false_eq (by simpa only [g59BitList, XSinV.GF2.xorFold, List.foldl_cons, List.foldl_nil, Bool.false_xor] using h)

theorem T30_xor (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    (v (wire .S1_lo 31) ^^ v (wire .S1_hi 31)) =
      (v (wire .S1_ca 30) ^^ v (wire .S1_is 31)) := by
  have hc : checkGates CutsetCircuit
      (g59BitList [wire .S1_lo 31, wire .S1_hi 31, wire .S1_ca 30, wire .S1_is 31])
      [23, 40] = true := by decide
  have h := g59_xor_identity_of_checkGates v hv hc
  exact xor4_false_eq (by simpa only [g59BitList, XSinV.GF2.xorFold, List.foldl_cons, List.foldl_nil, Bool.false_xor] using h)

theorem T31_xor (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    (v (wire .S1_lo 32) ^^ v (wire .S1_hi 32)) =
      (v (wire .S1_ca 31) ^^ v (wire .S1_is 32)) := by
  have hc : checkGates CutsetCircuit
      (g59BitList [wire .S1_lo 32, wire .S1_hi 32, wire .S1_ca 31, wire .S1_is 32])
      [42, 45] = true := by decide
  have h := g59_xor_identity_of_checkGates v hv hc
  exact xor4_false_eq (by simpa only [g59BitList, XSinV.GF2.xorFold, List.foldl_cons, List.foldl_nil, Bool.false_xor] using h)

theorem T32_xor (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    (v (wire .S1_lo 33) ^^ v (wire .S1_hi 33)) =
      (v (wire .S1_ca 32) ^^ v (wire .S1_is 33)) := by
  have hc : checkGates CutsetCircuit
      (g59BitList [wire .S1_lo 33, wire .S1_hi 33, wire .S1_ca 32, wire .S1_is 33])
      [79, 80] = true := by decide
  have h := g59_xor_identity_of_checkGates v hv hc
  exact xor4_false_eq (by simpa only [g59BitList, XSinV.GF2.xorFold, List.foldl_cons, List.foldl_nil, Bool.false_xor] using h)

theorem T33_xor (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    (v (wire .S1_lo 34) ^^ v (wire .S1_hi 34)) =
      (v (wire .S1_ca 33) ^^ v (wire .S1_is 34)) := by
  have hc : checkGates CutsetCircuit
      (g59BitList [wire .S1_lo 34, wire .S1_hi 34, wire .S1_ca 33, wire .S1_is 34])
      [98, 114] = true := by decide
  have h := g59_xor_identity_of_checkGates v hv hc
  exact xor4_false_eq (by simpa only [g59BitList, XSinV.GF2.xorFold, List.foldl_cons, List.foldl_nil, Bool.false_xor] using h)

theorem T34_xor (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    (v (wire .S1_lo 35) ^^ v (wire .S1_hi 35)) =
      (v (wire .S1_ca 34) ^^ v (wire .S1_is 35)) := by
  have hc : checkGates CutsetCircuit
      (g59BitList [wire .S1_lo 35, wire .S1_hi 35, wire .S1_ca 34, wire .S1_is 35])
      [116, 148] = true := by decide
  have h := g59_xor_identity_of_checkGates v hv hc
  exact xor4_false_eq (by simpa only [g59BitList, XSinV.GF2.xorFold, List.foldl_cons, List.foldl_nil, Bool.false_xor] using h)

theorem T35_xor (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    (v (wire .S1_lo 36) ^^ v (wire .S1_hi 36)) =
      (v (wire .S1_ca 35) ^^ v (wire .S1_is 36)) := by
  have hc : checkGates CutsetCircuit
      (g59BitList [wire .S1_lo 36, wire .S1_hi 36, wire .S1_ca 35, wire .S1_is 36])
      [1, 154] = true := by decide
  have h := g59_xor_identity_of_checkGates v hv hc
  exact xor4_false_eq (by simpa only [g59BitList, XSinV.GF2.xorFold, List.foldl_cons, List.foldl_nil, Bool.false_xor] using h)

theorem T36_xor (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    (v (wire .S1_lo 37) ^^ v (wire .S1_hi 37)) =
      (v (wire .S1_ca 36) ^^ v (wire .S1_is 37)) := by
  have hc : checkGates CutsetCircuit
      (g59BitList [wire .S1_lo 37, wire .S1_hi 37, wire .S1_ca 36, wire .S1_is 37])
      [158, 242] = true := by decide
  have h := g59_xor_identity_of_checkGates v hv hc
  exact xor4_false_eq (by simpa only [g59BitList, XSinV.GF2.xorFold, List.foldl_cons, List.foldl_nil, Bool.false_xor] using h)

theorem T37_xor (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    (v (wire .S1_lo 38) ^^ v (wire .S1_hi 38)) =
      (v (wire .S1_ca 37) ^^ v (wire .S1_is 38)) := by
  have hc : checkGates CutsetCircuit
      (g59BitList [wire .S1_lo 38, wire .S1_hi 38, wire .S1_ca 37, wire .S1_is 38])
      [252, 278] = true := by decide
  have h := g59_xor_identity_of_checkGates v hv hc
  exact xor4_false_eq (by simpa only [g59BitList, XSinV.GF2.xorFold, List.foldl_cons, List.foldl_nil, Bool.false_xor] using h)

theorem T38_xor (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    (v (wire .S1_lo 39) ^^ v (wire .S1_hi 39)) =
      (v (wire .S1_ca 38) ^^ v (wire .S1_is 39)) := by
  have hc : checkGates CutsetCircuit
      (g59BitList [wire .S1_lo 39, wire .S1_hi 39, wire .S1_ca 38, wire .S1_is 39])
      [172, 299, 359] = true := by decide
  have h := g59_xor_identity_of_checkGates v hv hc
  exact xor4_false_eq (by simpa only [g59BitList, XSinV.GF2.xorFold, List.foldl_cons, List.foldl_nil, Bool.false_xor] using h)

theorem T39_xor (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    (v (wire .S1_lo 40) ^^ v (wire .S1_hi 40)) =
      (v (wire .S1_ca 39) ^^ v (wire .S1_is 40)) := by
  have hc : checkGates CutsetCircuit
      (g59BitList [wire .S1_lo 40, wire .S1_hi 40, wire .S1_ca 39, wire .S1_is 40])
      [98, 255, 362, 386] = true := by decide
  have h := g59_xor_identity_of_checkGates v hv hc
  exact xor4_false_eq (by simpa only [g59BitList, XSinV.GF2.xorFold, List.foldl_cons, List.foldl_nil, Bool.false_xor] using h)

theorem T40_xor (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    (v (wire .S1_lo 41) ^^ v (wire .S1_hi 41)) =
      (v (wire .S1_ca 40) ^^ v (wire .S1_is 41)) := by
  have hc : checkGates CutsetCircuit
      (g59BitList [wire .S1_lo 41, wire .S1_hi 41, wire .S1_ca 40, wire .S1_is 41])
      [449, 450] = true := by decide
  have h := g59_xor_identity_of_checkGates v hv hc
  exact xor4_false_eq (by simpa only [g59BitList, XSinV.GF2.xorFold, List.foldl_cons, List.foldl_nil, Bool.false_xor] using h)

theorem T41_xor (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    (v (wire .S1_lo 42) ^^ v (wire .S1_hi 42)) =
      (v (wire .S1_ca 41) ^^ v (wire .S1_is 42)) := by
  have hc : checkGates CutsetCircuit
      (g59BitList [wire .S1_lo 42, wire .S1_hi 42, wire .S1_ca 41, wire .S1_is 42])
      [482, 483] = true := by decide
  have h := g59_xor_identity_of_checkGates v hv hc
  exact xor4_false_eq (by simpa only [g59BitList, XSinV.GF2.xorFold, List.foldl_cons, List.foldl_nil, Bool.false_xor] using h)

theorem T42_xor (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    (v (wire .S1_lo 43) ^^ v (wire .S1_hi 43)) =
      (v (wire .S1_ca 42) ^^ v (wire .S1_is 43)) := by
  have hc : checkGates CutsetCircuit
      (g59BitList [wire .S1_lo 43, wire .S1_hi 43, wire .S1_ca 42, wire .S1_is 43])
      [505, 506] = true := by decide
  have h := g59_xor_identity_of_checkGates v hv hc
  exact xor4_false_eq (by simpa only [g59BitList, XSinV.GF2.xorFold, List.foldl_cons, List.foldl_nil, Bool.false_xor] using h)

theorem T43_xor (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    (v (wire .S1_lo 44) ^^ v (wire .S1_hi 44)) =
      (v (wire .S1_ca 43) ^^ v (wire .S1_is 44)) := by
  have hc : checkGates CutsetCircuit
      (g59BitList [wire .S1_lo 44, wire .S1_hi 44, wire .S1_ca 43, wire .S1_is 44])
      [541, 542] = true := by decide
  have h := g59_xor_identity_of_checkGates v hv hc
  exact xor4_false_eq (by simpa only [g59BitList, XSinV.GF2.xorFold, List.foldl_cons, List.foldl_nil, Bool.false_xor] using h)

theorem T44_xor (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    (v (wire .S1_lo 45) ^^ v (wire .S1_hi 45)) =
      (v (wire .S1_ca 44) ^^ v (wire .S1_is 45)) := by
  have hc : checkGates CutsetCircuit
      (g59BitList [wire .S1_lo 45, wire .S1_hi 45, wire .S1_ca 44, wire .S1_is 45])
      [556, 557] = true := by decide
  have h := g59_xor_identity_of_checkGates v hv hc
  exact xor4_false_eq (by simpa only [g59BitList, XSinV.GF2.xorFold, List.foldl_cons, List.foldl_nil, Bool.false_xor] using h)

def T_xor_wires (j : Fin 16) : List Wire :=
  [wire .S1_lo ⟨29 + j.val + 1, by omega⟩,
    wire .S1_hi ⟨29 + j.val + 1, by omega⟩,
    wire .S1_ca ⟨29 + j.val, by omega⟩,
    wire .S1_is ⟨29 + j.val + 1, by omega⟩]

def T_xor_supports : List (List Nat) :=
  [[4, 8], [23, 40], [42, 45], [79, 80], [98, 114], [116, 148],
    [1, 154], [158, 242], [252, 278], [172, 299, 359],
    [98, 255, 362, 386], [449, 450], [482, 483], [505, 506],
    [541, 542], [556, 557]]

def T_xor_support (j : Fin 16) : List Nat := T_xor_supports.getD j.val []

theorem T_xor_check : ∀ j : Fin 16,
    checkGates CutsetCircuit (g59BitList (T_xor_wires j)) (T_xor_support j) = true := by
  decide

theorem T_xor_at (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v)
    (k : Nat) (hk29 : 29 ≤ k) (hk44 : k ≤ 44) :
    (v (wire .S1_lo ⟨k + 1, by omega⟩) ^^ v (wire .S1_hi ⟨k + 1, by omega⟩)) =
      (v (wire .S1_ca ⟨k, by omega⟩) ^^ v (wire .S1_is ⟨k + 1, by omega⟩)) := by
  let j : Fin 16 := ⟨k - 29, by omega⟩
  have hj : 29 + j.val = k := by dsimp [j]; omega
  have hc := T_xor_check j
  have h := g59_xor_identity_of_checkGates v hv hc
  have h4 : (v (wire .S1_lo ⟨29 + j.val + 1, by omega⟩) ^^
      v (wire .S1_hi ⟨29 + j.val + 1, by omega⟩) ^^
      v (wire .S1_ca ⟨29 + j.val, by omega⟩) ^^
      v (wire .S1_is ⟨29 + j.val + 1, by omega⟩)) = false := by
    simpa only [T_xor_wires, g59BitList, XSinV.GF2.xorFold, List.foldl_cons,
      List.foldl_nil, Bool.false_xor] using h
  have h' := xor4_false_eq h4
  simpa only [hj] using h'

/-! ## Gate membership facts -/

theorem ca30_mem :
    (⟨wire .S1_ca 30, .maj (wire .S1_ca 29) (wire .S1_hi 30) (wire .S1_lo 30)⟩ : Gate)
      ∈ CutsetCircuit := by decide

theorem cb47_mem :
    (⟨wire .S1_cb 47, .maj (wire .S1_cb 46) (wire .S1_is 30) (wire .S1_lo 47)⟩ : Gate)
      ∈ CutsetCircuit := by decide

theorem cb48_mem :
    (⟨wire .S1_cb 48, .maj (wire .S1_cb 47) (wire .S1_is 31) (wire .S1_lo 48)⟩ : Gate)
      ∈ CutsetCircuit := by decide

theorem cb63_mem :
    (⟨wire .S1_cb 63, .maj (wire .S1_cb 62) (wire .S1_is 46) (wire .S1_lo 63)⟩ : Gate)
      ∈ CutsetCircuit := by decide

theorem lo48_mem :
    (⟨wire .S1_lo 48, .xor [wire .S1_is 31, wire .S1_cb 47, wire .S1_out 48]⟩ : Gate)
      ∈ CutsetCircuit := by decide

theorem lo52_mem :
    (⟨wire .S1_lo 52, .xor [wire .S1_is 35, wire .S1_cb 51, wire .S1_out 52]⟩ : Gate)
      ∈ CutsetCircuit := by decide

theorem caGate_mem_fin : ∀ j : Fin 16,
    (⟨wire .S1_ca ⟨29 + j.val + 1, by omega⟩,
        .maj (wire .S1_ca ⟨29 + j.val, by omega⟩)
          (wire .S1_hi ⟨29 + j.val + 1, by omega⟩)
          (wire .S1_lo ⟨29 + j.val + 1, by omega⟩)⟩ : Gate) ∈ CutsetCircuit := by
  decide

theorem caGate_mem (k : Nat) (hk : 29 ≤ k) (hk44 : k ≤ 44) :
    (⟨wire .S1_ca ⟨k + 1, by omega⟩,
        .maj (wire .S1_ca ⟨k, by omega⟩) (wire .S1_hi ⟨k + 1, by omega⟩)
          (wire .S1_lo ⟨k + 1, by omega⟩)⟩ : Gate) ∈ CutsetCircuit := by
  let j : Fin 16 := ⟨k - 29, by omega⟩
  have h := caGate_mem_fin j
  have hj : 29 + j.val = k := by dsimp [j]; omega
  simpa only [hj] using h

theorem cbGate_mem_fin : ∀ j : Fin 17,
    (⟨wire .S1_cb ⟨29 + j.val + 18, by omega⟩,
        .maj (wire .S1_cb ⟨29 + j.val + 17, by omega⟩)
          (wire .S1_is ⟨29 + j.val + 1, by omega⟩)
          (wire .S1_lo ⟨29 + j.val + 18, by omega⟩)⟩ : Gate) ∈ CutsetCircuit := by
  decide

theorem cbGate_mem (k : Nat) (hk : 29 ≤ k) (hk45 : k ≤ 45) :
    (⟨wire .S1_cb ⟨k + 18, by omega⟩,
        .maj (wire .S1_cb ⟨k + 17, by omega⟩) (wire .S1_is ⟨k + 1, by omega⟩)
          (wire .S1_lo ⟨k + 18, by omega⟩)⟩ : Gate) ∈ CutsetCircuit := by
  let j : Fin 17 := ⟨k - 29, by omega⟩
  have h := cbGate_mem_fin j
  have hj : 29 + j.val = k := by dsimp [j]; omega
  simpa only [hj] using h

/-! ## Basic majority derivative identities -/

theorem maj3_toggle_first (a b c : Bool) :
    maj3 (a ^^ true) b c = (maj3 a b c ^^ (b ^^ c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem maj3_toggle_first_two (a b c : Bool) :
    maj3 (a ^^ true) (b ^^ true) c = (maj3 a b c ^^ (true ^^ a ^^ b)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem maj3_toggle_all (a b c x : Bool) :
    maj3 (a ^^ x) (b ^^ x) (c ^^ x) = (maj3 a b c ^^ x) := by
  cases a <;> cases b <;> cases c <;> cases x <;> rfl

theorem g59_hi31_linear (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    (v (wire .S1_hi 31) ^^ v (wire .S1_out 31) ^^ v (wire .S1_is 31) ^^
        v (wire .S1_is 14) ^^ v (wire .S1_ca 30) ^^ v (wire .S1_cb 30)) = false := by
  have hc : checkGates CutsetCircuit
      (g59BitList [wire .S1_hi 31, wire .S1_out 31, wire .S1_is 31, wire .S1_is 14,
        wire .S1_ca 30, wire .S1_cb 30]) [23, 39, 40] = true := by decide
  have h := g59_xor_identity_of_checkGates v hv hc
  simpa only [g59BitList, XSinV.GF2.xorFold, List.foldl_cons, List.foldl_nil, Bool.false_xor] using h

theorem g59_base_is30 (v : Valuation)
    (hv : ∀ g ∈ CutsetCircuit, v g.lhs = g.op.eval v) :
    v (wire .S1_is 30) =
      (v (wire .S1_lo 30) ^^ (v (wire .S1_hi 30) ^^ v (wire .S1_ca 29))) := by
  have hc : checkGates CutsetCircuit
      (g59BitList [wire .S1_is 30, wire .S1_lo 30, wire .S1_hi 30, wire .S1_ca 29])
      [4, 8] = true := by decide
  have h := g59_xor_identity_of_checkGates v hv hc
  have h4 : (v (wire .S1_is 30) ^^ v (wire .S1_lo 30) ^^
      v (wire .S1_hi 30) ^^ v (wire .S1_ca 29)) = false := by
    simpa only [g59BitList, XSinV.GF2.xorFold, List.foldl_cons, List.foldl_nil, Bool.false_xor] using h
  exact bool_eq_of_xor4_false h4

theorem g59_T29_eq_aBit (v : Valuation) (g : W40)
    (hv : ∀ g₀ ∈ CutsetCircuit, v g₀.lhs = g₀.op.eval v)
    (hp : ∀ p ∈ guessPins, v p.wire = g.getLsbD p.bit.val) :
    Tval v 29 = aBit g := by
  have hval : Tval v 29 = (v (wire .S1_ca 29) ^^ v (wire .S1_is 30)) := by
    rfl
  rw [hval, g59_base_is30 v hv]
  have hcancel : (v (wire .S1_ca 29) ^^
      (v (wire .S1_lo 30) ^^ (v (wire .S1_hi 30) ^^ v (wire .S1_ca 29)))) =
      (v (wire .S1_lo 30) ^^ v (wire .S1_hi 30)) := by
    cases v (wire .S1_ca 29) <;> cases v (wire .S1_lo 30) <;>
      cases v (wire .S1_hi 30) <;> rfl
  rw [hcancel]
  rw [Bool.xor_comm (v (wire .S1_lo 30)) (v (wire .S1_hi 30))]
  exact baseline_A v g hv hp

end XSinV.Opt.KActivityKernel
