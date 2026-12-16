import FastPoleArithmetic
import FastSeedCode

namespace Rectangles.Analysis.Digits.Fast.Tensor
variable {u i : ℕ}

theorem Cap.extraBound (hu : Cap u i) : extra u ≤ i+3 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  have ht := Nat.one_le_two_pow (n:=i)
  unfold Cap at hu
  rw [pow_add]; omega

end Rectangles.Analysis.Digits.Fast.Tensor
