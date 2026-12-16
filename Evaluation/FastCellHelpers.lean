import FastCellService

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w n : ℕ} 

namespace Cells
open Line
variable {ι : Type} {v : ι → ℤ}

theorem uintOfDecoded (hw : 0 < w) {u : Word w} (h : decode u = (n:ℤ)) :
    u.val = n := by
  have he : (2:ℕ)^w = 2^(w-1)*2 := by
    conv => lhs; rw [show w = w-1+1 by omega,pow_succ]
  have hp : (2:ℕ)^(w-1) < 2^w := Nat.pow_lt_pow_right (by decide) (by omega)
  have hh : (high w).val = (2:ℕ)^(w-1) := by
    rw [highEq hw,← Nat.cast_ofNat (R:=Word w) (n:=2),← Nat.cast_pow,valNat hp]
  rw [decode,addEq,Fin.val_add,hh] at h
  have hu := u.isLt
  have hk : (2:ℤ)^(w-1) = ((2^(w-1):ℕ):ℤ) := by simp
  rw [hk] at h
  by_cases hm : u.val + 2^(w-1) < 2^w
  · rw [Nat.mod_eq_of_lt hm] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : 2^w ≤ u.val + 2^(w-1)),
      Nat.mod_eq_of_lt (by omega : u.val + 2^(w-1) - 2^w < 2^w)] at h
    omega

namespace Formula

instance : Add (Formula ι) := ⟨pair .plus⟩
instance : Sub (Formula ι) := ⟨pair .minus⟩
instance : Mul (Formula ι) := ⟨pair .times⟩
instance (i : ℕ) : OfNat (Formula ι) i := ⟨nat i⟩

def less (x y : Formula ι) := pair .less x y
def quot (x y : Formula ι) := pair .quotient x y
def round (x y : Formula ι) := pair .nearest x y
def clamp (x : Formula ι) := less 0 x * x

variable (x y : Formula ι) (V : ι → ℤ)

@[simp] theorem evalInput (i : ι) : eval V (input i) = V i := rfl
@[simp] theorem evalNat (i : ℕ) : eval V (nat i) = i := rfl
@[simp] theorem evalNumber (i : ℕ) : eval V (OfNat.ofNat i) = (i:ℤ) := rfl
@[simp] theorem evalPlus : eval V (x+y) = eval V x + eval V y := rfl
@[simp] theorem evalMinus : eval V (x-y) = eval V x - eval V y := rfl
@[simp] theorem evalTimes : eval V (x*y) = eval V x * eval V y := rfl
@[simp] theorem evalLess : eval V (less x y) = if eval V x < eval V y then 1 else 0 := rfl
@[simp] theorem evalQuot : eval V (quot x y) = eval V x / eval V y := rfl
@[simp] theorem evalRound : eval V (round x y) = Fixed.nearest (eval V x) (eval V y) := rfl
@[simp] theorem evalClamp : eval V (clamp x) = ((eval V x).toNat : ℤ) := by
  rw [clamp,evalTimes,evalLess,evalNumber,Int.natCast_zero]
  split <;> simp only [one_mul,zero_mul] <;> omega

@[simp] theorem validInput (i : ι) : valid V (input i) := True.intro
@[simp] theorem validNat (i : ℕ) : valid V (nat i) := True.intro
@[simp] theorem validNumber (i : ℕ) : valid V (OfNat.ofNat i) := True.intro
@[simp] theorem validPlus : valid V (x+y) ↔ valid V x ∧ valid V y := by
  exact and_congr_right fun _ ↦ and_iff_left True.intro
@[simp] theorem validMinus : valid V (x-y) ↔ valid V x ∧ valid V y := by
  exact and_congr_right fun _ ↦ and_iff_left True.intro
@[simp] theorem validTimes : valid V (x*y) ↔ valid V x ∧ valid V y := by
  exact and_congr_right fun _ ↦ and_iff_left True.intro
@[simp] theorem validLess : valid V (less x y) ↔ valid V x ∧ valid V y := by
  exact and_congr_right fun _ ↦ and_iff_left True.intro
@[simp] theorem validQuot : valid V (quot x y) ↔ valid V x ∧ valid V y ∧ 0 < eval V y :=
  Iff.rfl
@[simp] theorem validRound : valid V (round x y) ↔ valid V x ∧ valid V y ∧ 0 < eval V y :=
  Iff.rfl
@[simp] theorem evalZero : eval V 0 = 0 := rfl
@[simp] theorem evalOne : eval V 1 = 1 := rfl
@[simp] theorem validZero : valid V 0 := True.intro
@[simp] theorem validOne : valid V 1 := True.intro
@[simp] theorem validClamp : valid V (clamp x) ↔ valid V x := by simp [clamp]

end Formula
end Cells

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
