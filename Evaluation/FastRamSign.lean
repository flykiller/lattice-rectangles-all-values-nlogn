import FastSignedFold
import FastDivisionService

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w R : ℕ} {s : Bank w} {x y : ℤ}

def signWord (x : Word w) : Word w := alu .lt (alu .add x x) x

theorem overflowTest (u : Word w) :
    (alu .add u u).val < u.val ↔ 2^w ≤ u.val + u.val := by
  change (u.val+u.val) % 2^w < u.val ↔ _
  have := u.isLt
  by_cases hh : u.val+u.val < 2^w
  · rw [Nat.mod_eq_of_lt hh]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : 2^w ≤ u.val+u.val),
      Nat.mod_eq_of_lt (by omega : u.val+u.val-2^w < 2^w)]
    omega

theorem overflowSigned (hx : Width.Small R x) (hw : R+1 < w) :
    (alu .add (x:Word w) (x:Word w)).val < (x:Word w).val ↔ x < 0 := by
  have hh := signedFlag hx hw
  have he : w-1 < 2^w := lt_of_le_of_lt (Nat.sub_le ..) Nat.lt_two_pow_self
  rw [shift,valNat he,Nat.div_eq_zero_iff,or_iff_right (by positivity)] at hh
  have hp : (2:ℕ)^w = 2^(w-1)*2 := by
    conv => lhs; rw [show w = w-1+1 by omega,pow_succ]
  rw [overflowTest]
  omega

theorem signWordEq (hx : Width.Small R x) (hw : R+1 < w) :
    signWord (x:Word w) = if x < 0 then 1 else 0 := by
  change wrap w (if (alu .add (x:Word w) (x:Word w)).val < (x:Word w).val then 1 else 0) = _
  by_cases h : x < 0
  · rw [ite_eq_left ((overflowSigned hx hw).mpr h),ite_eq_left h,wrapEq,Nat.cast_one]
  · rw [ite_eq_right (mt (overflowSigned hx hw).mp h),ite_eq_right h,wrapEq,Nat.cast_zero]

theorem signWordVal (hx : Width.Small R x) (hw : R+1 < w) :
    (signWord (x:Word w)).val = 0 ↔ 0 ≤ x := by
  rw [signWordEq hx hw]
  by_cases h : x < 0
  · rw [ite_eq_left h,oneVal (by omega)]
    omega
  · rw [ite_eq_right h]
    exact iff_of_true rfl (by omega)

def compareSigned : Block :=
  .op .sub 2 0 1 ▷ .op .add 3 2 2 ▷ .op .lt 2 3 2

def compared (s : Bank w) := gate (gate (gate s .sub 2 0 1) .add 3 2 2) .lt 2 3 2

theorem compareSignedSpec (z : Word w) (h0 : s 0 = (x:Word w)) (h1 : s 1 = (y:Word w))
    (hx : Width.Small R x) (hy : Width.Small R y) (hw : R+2 < w) :
    Does z compareSigned s (compared s) 3 ∧
      compared s 2 = (if x < y then 1 else 0) ∧ compared s 0 = s 0 ∧ compared s 1 = s 1 ∧
      compared s 5 = s 5 ∧ compared s 6 = s 6 ∧ compared s 7 = s 7 := by
  refine ⟨.seq (.op ..) (.seq (.op ..) (.op ..)),?_,rfl,rfl,rfl,rfl,rfl⟩
  change signWord (alu .sub (s 0) (s 1)) = _
  rw [subEq,h0,h1,← Int.cast_sub,signWordEq (hx.diff hy) hw]
  simp only [sub_neg]


end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
