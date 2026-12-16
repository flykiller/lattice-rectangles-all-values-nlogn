import FastPanelIndex

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

def back (N : ℕ) := grid N - band N % grid N

noncomputable section

def point (N j r : ℕ) := (boosted N : ℂ)^j * root (grid N)^r * root (grid N)^back N

theorem wrap (N j : ℕ) : root (grid N)^(j % grid N) = root (grid N)^j := by
  have h := (Poles.primitiveRoot (gridAll N).1).eq_orderOf
  rw [show j % grid N = j % orderOf (root (grid N)) by rw [← h]]
  exact pow_mod_orderOf _ _

theorem cancel (N : ℕ) : root (grid N)^band N * root (grid N)^back N = 1 := by
  rw [← wrap N (band N),← pow_add,back,
    Nat.add_sub_of_le (Nat.mod_lt (band N) (gridAll N).1).le]
  exact (Poles.primitiveRoot (gridAll N).1).pow_eq_one

theorem exactPoint (N s j : ℕ) : point N j (residue N s j) = safePoint N s^j := by
  rw [point,residue,wrap,pow_add,safePoint,mul_pow,← pow_mul]
  linear_combination (boosted N : ℂ)^j * root (grid N)^(s*j) * cancel N

theorem unitRoot (N : ℕ) : ‖root (grid N)‖ = 1 :=
  (Poles.primitiveRoot (gridAll N).1).norm'_eq_one (gridAll N).1.ne'

theorem radial (N : ℕ) : ‖(boosted N : ℂ)‖ ≤ 1 := by
  obtain ⟨hl,hu⟩ : 0 < boosted N ∧ boosted N < 1 := radiusUnit _ _ (gridAll N).1
  rw [Complex.norm_real,Real.norm_of_nonneg hl.le]
  exact hu.le

theorem disk (N j r : ℕ) : ‖point N j r‖ ≤ 1 := by
  rw [point,norm_mul,norm_mul,norm_pow,norm_pow,norm_pow,unitRoot,one_pow,one_pow,mul_one,mul_one]
  exact pow_le_one₀ (norm_nonneg _) (radial N)

end

end Rectangles.Analysis.Digits.Fast.Panel
