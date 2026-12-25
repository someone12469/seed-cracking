import XSinV.Opt.KCover
import XSinV.Circuit.M1

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Canonical A0: kernel-only arithmetic proof of `CanonicalA0`

`CanonicalA0` says that at the arithmetic canonical guess
`canonicalGuess s`, the three guess parity bits satisfy
`q0 = 1 ∧ q2 = 1 → q1 = 1`.

The proof here uses only the bit formulas of `canonicalWires`, the
`BitVec` addition bit theorem `BitVec.getLsbD_add`, and the carry
recurrence `BitVec.carry_succ`.  No `bv_decide`, `native_decide`, or new
axiom is used.

The five relevant canonical-guess bits are

```text
bit 16 = S2_hi[41] = t[13]       = lo[13]  xor hi[13]
bit 23 = S1_ca[14] = carry 15
bit 24 = S1_ca[12] = carry 13
bit 31 = S1_is[14] = sum[14]      = lo[14] xor hi[14] xor carry 14
```

With `lo[13] xor hi[13] = 1`, the recurrence at bit 13 gives
`carry 14 = carry 13`; then `q2 = carry 13 xor sum[14] = 1` gives
`lo[14] xor hi[14] = 1`; the recurrence at bit 14 then gives
`carry 15 = carry 14`, and `q1 = carry 15 xor sum[14] = 1`.
-/

namespace XSinV.Opt

open XSinV

/-- The `i`-th bit of `carryMask x y (x + y)` is the carry into bit `i+1`. -/
theorem carryMask_getLsbD (x y : W64) (i : Nat) (hi : i < 64) :
    (carryMask x y (x + y)).getLsbD i = BitVec.carry (i + 1) x y false := by
  unfold carryMask
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and,
    BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_add hi,
    BitVec.carry_succ]
  simp only [hi, decide_true, Bool.true_and]
  cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;>
    cases hc : BitVec.carry i x y false <;> simp [Bool.atLeastTwo]

/-- If the two addend bits differ, a carry-in simply propagates. -/
theorem atLeastTwo_eq_of_xor_true {a b c : Bool} (h : (a ^^ b) = true) :
    Bool.atLeastTwo a b c = c := by
  cases a <;> cases b <;> simp_all [Bool.atLeastTwo]

/-- At canonical guesses, guess bit 16 is `S2_hi[41] = (lo xor hi)[13]`. -/
theorem canonicalGuess_bit16 (s : State) :
    (canonicalGuess s).getLsbD 16 = (s.lo.getLsbD 13 ^^ s.hi.getLsbD 13) := by
  have h := canonicalGuess_getLsbD s (⟨16, (wire .S2_hi 41)⟩ : GuessPin) (by decide)
  change BitVec.getLsbD (canonicalGuess s) 16 =
    canonicalWires s (wire .S2_hi (41 : Fin 64)) at h
  rw [h]
  simp only [canonicalWires, wire]
  change (BitVec.rotateLeft (s.lo ^^^ s.hi) 28).getLsbD 41 =
    (s.lo.getLsbD 13 ^^ s.hi.getLsbD 13)
  rw [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_xor]
  simp

/-- At canonical guesses, guess bit 23 is `S1_ca[14]`, i.e. carry 15. -/
theorem canonicalGuess_bit23 (s : State) :
    (canonicalGuess s).getLsbD 23 = BitVec.carry 15 s.lo s.hi false := by
  have h := canonicalGuess_getLsbD s (⟨23, (wire .S1_ca 14)⟩ : GuessPin) (by decide)
  change BitVec.getLsbD (canonicalGuess s) 23 =
    canonicalWires s (wire .S1_ca (14 : Fin 64)) at h
  rw [h]
  simp only [canonicalWires, wire]
  change (carryMask s.lo s.hi (s.lo + s.hi)).getLsbD 14 = _
  rw [carryMask_getLsbD s.lo s.hi 14 (by decide)]

/-- At canonical guesses, guess bit 24 is `S1_ca[12]`, i.e. carry 13. -/
theorem canonicalGuess_bit24 (s : State) :
    (canonicalGuess s).getLsbD 24 = BitVec.carry 13 s.lo s.hi false := by
  have h := canonicalGuess_getLsbD s (⟨24, (wire .S1_ca 12)⟩ : GuessPin) (by decide)
  change BitVec.getLsbD (canonicalGuess s) 24 =
    canonicalWires s (wire .S1_ca (12 : Fin 64)) at h
  rw [h]
  simp only [canonicalWires, wire]
  change (carryMask s.lo s.hi (s.lo + s.hi)).getLsbD 12 = _
  rw [carryMask_getLsbD s.lo s.hi 12 (by decide)]

/-- At canonical guesses, guess bit 31 is `S1_is[14]`, i.e. sum bit 14. -/
theorem canonicalGuess_bit31 (s : State) :
    (canonicalGuess s).getLsbD 31 =
      (s.lo.getLsbD 14 ^^ (s.hi.getLsbD 14 ^^
        BitVec.carry 14 s.lo s.hi false)) := by
  have h := canonicalGuess_getLsbD s (⟨31, (wire .S1_is 14)⟩ : GuessPin) (by decide)
  change BitVec.getLsbD (canonicalGuess s) 31 =
    canonicalWires s (wire .S1_is (14 : Fin 64)) at h
  rw [h]
  simp only [canonicalWires, wire]
  change (s.lo + s.hi).getLsbD 14 = _
  rw [BitVec.getLsbD_add (by decide : 14 < 64)]

/-- The canonical A0 implication is a consequence of the binary addition bits. -/
theorem canonicalA0 : CanonicalA0 := by
  intro s h
  rcases h with ⟨hq0, hq2⟩
  simp only [q0Bit, q1Bit, q2Bit, bitParity, Bool.xor_false] at hq0 hq2 ⊢
  rw [canonicalGuess_bit16] at hq0
  rw [canonicalGuess_bit24, canonicalGuess_bit31] at hq2
  rw [canonicalGuess_bit23, canonicalGuess_bit31]
  have hc14 : BitVec.carry 14 s.lo s.hi false =
      BitVec.carry 13 s.lo s.hi false := by
    rw [show (14 : Nat) = 13 + 1 from rfl, BitVec.carry_succ]
    exact atLeastTwo_eq_of_xor_true hq0
  have hxy14 : (s.lo.getLsbD 14 ^^ s.hi.getLsbD 14) = true := by
    have h := hq2
    rw [hc14] at h
    cases hl : s.lo.getLsbD 14 <;> cases hh : s.hi.getLsbD 14 <;>
      cases hc : BitVec.carry 13 s.lo s.hi false <;> simp_all
  have hc15 : BitVec.carry 15 s.lo s.hi false =
      BitVec.carry 14 s.lo s.hi false := by
    rw [show (15 : Nat) = 14 + 1 from rfl, BitVec.carry_succ]
    exact atLeastTwo_eq_of_xor_true hxy14
  rw [hc15, hc14]
  cases hl : s.lo.getLsbD 14 <;> cases hh : s.hi.getLsbD 14 <;>
    cases hc : BitVec.carry 13 s.lo s.hi false <;> simp_all

end XSinV.Opt
