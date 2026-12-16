import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace Rectangles.Analysis
open Real Filter
open scoped Topology

def gamma : ℝ := 4 * π / (9 * log 2)
def radius (M P : ℕ) := exp (-2 * π * (2 * P + 5) / (9 * M))

theorem gammaBounds : 2 < gamma ∧ gamma < 2.015 := by
  have pos : 0 < 9 * log 2 := by linarith [log_two_gt_d9]
  unfold gamma
  constructor
  · rw [lt_div_iff₀ pos]; linarith [pi_gt_d4, log_two_lt_d9]
  · rw [div_lt_iff₀ pos]; linarith [pi_lt_d4, log_two_gt_d9]

theorem radiusUnit (M P : ℕ) (hM : 0 < M) :
    0 < radius M P ∧ radius M P < 1 := by
  refine ⟨exp_pos _, exp_lt_one_iff.mpr ?_⟩
  apply div_neg_of_neg_of_pos _ (by positivity)
  have : 0 < 2 * π * (2 * (P : ℝ) + 5) := by positivity
  linarith

theorem radiusPow (M P : ℕ) (hM : 0 < M) :
    radius M P ^ M = exp (-2 * π * (2 * P + 5) / 9) := by
  unfold radius
  rw [← exp_nat_mul]
  congr 1
  have : (M : ℝ) ≠ 0 := by positivity
  field_simp

theorem radiusBound (N M P : ℕ) (hN : 0 < N) (hM : 0 < M) (hP : N ≤ 2^P) :
    radius M P ^ M ≤ (N : ℝ) ^ (-gamma) := by
  have hc : (N : ℝ) ≤ 2^P := by exact_mod_cast hP
  have pos : 0 < (N : ℝ) := by positivity
  have hl := log_le_log pos hc
  rw [log_pow] at hl
  have logpos : 0 < log 2 := by linarith [log_two_gt_d9]
  rw [radiusPow _ _ hM, Real.rpow_def_of_pos pos, Real.exp_le_exp]
  calc
    _ ≤ ((P : ℝ) * log 2) * (-gamma) := by
      have e : log 2 * gamma = 4 * π / 9 := by
        unfold gamma
        field_simp
      rw [mul_neg, mul_assoc (P : ℝ), e]
      linarith [pi_pos]
    _ ≤ _ := mul_le_mul_of_nonpos_right hl (by linarith [gammaBounds.1])

theorem smallRadius (N M P : ℕ) (hN : 2 ≤ N) (hM : 0 < M) (hP : N ≤ 2^P) :
    radius M P ^ M ≤ (1/2 : ℝ) := by
  have h : (2 : ℝ) ≤ N := by exact_mod_cast hN
  refine (radiusBound N M P (by omega) hM hP).trans ?_
  calc
    _ ≤ (N : ℝ) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [gammaBounds.1])
    _ ≤ _ := by
      rw [Real.rpow_neg (by positivity),Real.rpow_one,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h

/-- A common power saving for all arc widths used by the algorithm. -/
def kappa (x : ℝ) := (19 + 15*x)/32
def alpha (x : ℝ) := 15 * π * kappa x / (16 * log 2)

theorem omissionMargin (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 2/3) :
    5/2 + gamma*x - alpha x < -7/1000 := by
  have logpos : 0 < log 2 := by linarith [log_two_gt_d9]
  have eg : log 2 * gamma = 4 * π / 9 := by unfold gamma; field_simp
  have ea : log 2 * alpha x = 15 * π * (19 + 15*x) / 512 := by
    unfold alpha kappa
    field_simp
    ring
  apply lt_of_mul_lt_mul_left _ logpos.le
  rw [mul_sub,mul_add,← mul_assoc (log 2) gamma,eg,ea]
  linarith [pi_gt_d4,log_two_lt_d9,mul_le_mul_of_nonneg_right pi_lt_d4.le hx]

theorem activeMargins :
    2*gamma/3 < 11/8 ∧ 2*gamma/3 < 87/64 ∧ 2*gamma/3 < 88/64 := by
  constructor
  · linarith [gammaBounds.2]
  constructor <;> linarith [gammaBounds.2]

theorem tailTendsToZero (C : ℝ) :
    Tendsto (fun N : ℕ => C * (Real.log (N : ℝ))^3 / (N : ℝ)^(gamma-2))
      atTop (𝓝 0) := by
  have ht := ((isLittleO_log_rpow_rpow_atTop 3
    (show 0 < gamma - 2 by linarith [gammaBounds.1])).tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have eq (x : ℝ) : x ^ (3 : ℝ) = x ^ (3 : ℕ) := by
    exact_mod_cast Real.rpow_natCast x 3
  simpa only [Function.comp_def,eq,mul_zero,← mul_div_assoc] using ht.const_mul C
end Rectangles.Analysis
