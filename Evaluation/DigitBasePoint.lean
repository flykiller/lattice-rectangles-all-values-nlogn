import DigitPhase
import UniformGuard
namespace Rectangles.Analysis.Digits
open Line Line.Fixed Safe Seeds Poles
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
def limit (a : Code) (M : ℕ) : Code := ⟨M,a.eval⟩

def radialInv (N : ℕ) : Code := ⟨2^64, fun H =>
  digit H (common H) false (radialFactor N) (9*grid N)⟩
def pointCode (N s : ℕ) := mul (inv 1 (radialInv N)) (phase (grid N) s)

variable {N : ℕ}

theorem radialGood (hn : 2 ≤ N) : Good (radialInv N) (boosted N:ℂ)⁻¹ := by
  have hm : 0 < grid N := by have := (gridBounds N hn).1; omega
  let z := argument false (radialFactor N) (9*grid N)
  have hz : ‖z‖ ≤ 32 := Seeds.angleBound false (by positivity) (radialSmall hn)
  rw [← radialEq]
  refine ⟨?_,fun H => seedCorrect H (by positivity) (radialSmall hn) (radialPositive N)⟩
  change ‖Complex.exp z‖ ≤ (↑((2:ℕ)^64):ℝ)
  push_cast
  rw [Complex.norm_exp]
  refine le_trans (Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz)) ?_
  rw [show (32:ℝ) = (32:ℕ) * (1:ℝ) by norm_num,Real.exp_nat_mul]
  exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le
    (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 32) (by norm_num)

theorem pointNorm (hn : 2 ≤ N) (s : ℕ) : ‖safePoint N s‖ = boosted N ∧ boosted N < 1 := by
  have hm : 0 < grid N := by have := (gridBounds N hn).1; omega
  obtain ⟨hl,hu⟩ : 0 < boosted N ∧ boosted N < 1 := radiusUnit _ _ hm
  exact ⟨by rw [safePoint,norm_mul,norm_pow,(primitiveRoot hm).norm'_eq_one hm.ne',
    one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl],hu⟩

theorem pointGood (hn : 2 ≤ N) (s : ℕ) : Good (pointCode N s) (safePoint N s) := by
  have hm : 0 < grid N := by have := (gridBounds N hn).1; omega
  obtain ⟨hl,hu⟩ : 0 < boosted N ∧ boosted N < 1 := radiusUnit _ _ hm
  have h : ‖((boosted N:ℂ)⁻¹)⁻¹‖ ≤ (↑(1:ℕ):ℝ) := by
    rw [inv_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl,Nat.cast_one]
    exact hu.le
  have he := (radialGood hn).inverse (inv_ne_zero (Complex.ofReal_ne_zero.mpr hl.ne')) h
  rw [inv_inv] at he
  exact he.product (goodPhase hm s)

end Rectangles.Analysis.Digits
