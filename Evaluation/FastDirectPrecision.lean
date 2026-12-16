import FastQueryCore
import FastRegSpec
import T06Target
namespace Rectangles.Analysis.Digits.Fast.Direct
open Line Line.Fixed Safe Far Level Transfer
open Series (Fraction)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b l r : ℕ} {w p : Bool}

theorem toleranceBound (N s : ℕ) :
    8*wideTol N s + stepSize (coeffBits N) ≤ 2*stepSize (workBits N) := by
  have ht := Safe.totalPos N s
  have hh : stepSize (coeffBits N) ≤ stepSize (workBits N) :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by unfold coeffBits; omega))
  have hs : 0 ≤ stepSize (workBits N) := small _
  have hx : Safe.tolerance N s ≤ stepSize (workBits N)/16 :=
    div_le_div_of_nonneg_left hs (by norm_num) (by linarith)
  have hy : Line.margin N s ≤ stepSize (workBits N)/16 :=
    div_le_div_of_nonneg_left hs (by norm_num) (by nlinarith)
  unfold wideTol
  linarith

theorem cubeScale (hn : 2 ≤ N) : 2*stepSize (workBits N)*(N:ℝ)^3 ≤ 1 := by
  have hg : (N:ℝ) ≤ 2^Safe.levels N := by
    exact_mod_cast (gridBounds N hn).1.le
  have h : 2*(N:ℝ)^3 ≤ 2^workBits N := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hg 3)
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← pow_mul,← pow_succ']
    apply pow_le_pow_right₀ (by norm_num)
    unfold workBits Safe.guardBits
    omega
  rw [stepSize,mul_right_comm,← div_eq_mul_inv,div_le_one (by positivity)]
  exact h

theorem eighth {e : ℝ} (hn : 2 ≤ N) (he : 0 ≤ e)
    (hu : e ≤ 8*wideTol N s + stepSize (coeffBits N)) (w : Bool) :
    e^8 * (N:ℝ)^(if w then 19 else 23 : ℕ) ≤ 1 := by
  have h₁ : e * (N:ℝ)^3 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (hu.trans (toleranceBound N s)) (by positivity)).trans (cubeScale hn)
  have h₂ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hh := pow_le_pow_left₀ (by positivity) h₁ 8
  rw [mul_pow,← pow_mul,one_pow] at hh
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₂ (by split <;> decide))
    (by positivity : 0 ≤ e^8)).trans hh

theorem normalize (v : Fraction) :
    0 < (positive v).den ∧ Series.val (positive v) = Series.val v := by
  unfold positive
  split
  · next h => simp [Series.val,h]
  · split
    · next h => simp [Series.val,h]
    · exact ⟨by omega,rfl⟩

