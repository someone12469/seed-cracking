import Init

/-!
# XSinV specification: 64-bit xoroshiro128++ and two-output preimages

The definitions in this file are the mathematical reference used by the Lean
prototype.  They use Lean core's `BitVec 64` arithmetic only (no Mathlib).
-/

namespace XSinV

abbrev W64 := BitVec 64
abbrev W40 := BitVec 40
abbrev Output := W64 × W64

structure State where
  lo : W64
  hi : W64
deriving DecidableEq, Repr

/-- 64-bit left rotate. -/
def rotl (x : W64) (k : Nat) : W64 := x.rotateLeft k

/-- xoroshiro128++ state transition, with 64-bit wrapping arithmetic. -/
def Step (s : State) : State :=
  let t := s.lo ^^^ s.hi
  { lo := rotl s.lo 49 ^^^ t ^^^ (t <<< 21)
    hi := rotl t 28 }

/-- One 64-bit xoroshiro128++ output word. -/
def Rnd (s : State) : W64 :=
  rotl (s.lo + s.hi) 17 + s.lo

/-- Exact two-output observation supplied by the beam. -/
def Out (s : State) : Output :=
  (Rnd s, Rnd (Step s))

/-- All states producing a fixed two-word observation.  State uniqueness is
not claimed: a full-domain audit already found six states for one pair. -/
def Preimage (o : Output) : State → Prop :=
  fun s => Out s = o

/-- Carry-out mask of `x + y = sum`: bit i is the carry out of bit i. -/
def carryMask (x y sum : W64) : W64 :=
  (x &&& y) ||| ((x ^^^ y) &&& ~~~sum)

/-- Little-endian Boolean vector to a 64-bit word. -/
def wordOfBits (f : Fin 64 → Bool) : W64 :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (by rw [List.length_ofFn])

theorem wordOfBits_getLsbD (f : Fin 64 → Bool) (i : Nat) (hi : i < 64) :
    (wordOfBits f).getLsbD i = f ⟨i, hi⟩ := by
  unfold wordOfBits
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hi]

/-- Repacking a word's little-endian bits returns the original word. -/
theorem wordOfBits_of_word (x : W64) :
    wordOfBits (fun i => x.getLsbD i.val) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [wordOfBits_getLsbD (fun i => x.getLsbD i.val) i hi]

/-- Definitional sanity check. -/
theorem out_zero : Out { lo := 0, hi := 0 } = (0, 0) := by decide

/-- A published xsinv fixture, evaluated by the Lean kernel. -/
theorem fixture_out :
    Out { lo := 0xe29eb9121fae9a64#64, hi := 0x17d792deebf9a8a9#64 } =
      (0x7a80d062a5ca8f50#64, 0x66a7e267206c1c57#64) := by decide

end XSinV
