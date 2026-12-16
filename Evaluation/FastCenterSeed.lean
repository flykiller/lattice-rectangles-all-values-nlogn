import FastSeedBank
import FastLevelPowers
namespace Rectangles.Analysis.Digits.Fast.Center
open Line Line.Fixed Safe Far Line.ZTransform
open Series (Counted asC rawPhase factor)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s b k d j m i : ℕ} {w p : Bool}

-- Both powers of the inverse common phase scale share a single evaluation.





theorem twiceGood {a : Code} {z : ℂ} (ha : Good a z) (B : ℕ) :
    ‖unpack B (twice a B).first-z‖ ≤ stepSize B ∧
    ‖unpack B (twice a B).second-z^2‖ ≤ stepSize B := by
  constructor
  · rw [twice]
    dsimp only
    rw [shrinkEq B]
    apply rounded
    refine (ha.accurate _).trans ?_
    have h := precisionStep B (extra (a.bound+a.bound+1)) 1
      (le_trans (by omega : 4*1 ≤ 4*(a.bound+a.bound+1)+4)
        (Nat.le_pow_clog (by decide : 1 < 2) _))
    simpa only [Nat.cast_one,one_mul] using h
  · rw [pow_two]
    exact (ha.product ha).accurate B

theorem baseGood (N m : ℕ) : Good (base (size N m)) ((factor N m:ℂ)⁻¹) := by
  have hp := Real.pi_gt_three
  have h : ‖((↑(2:ℕ):ℂ) * (Real.pi:ℂ))⁻¹‖ ≤ ((1:ℕ):ℝ) := by
    rw [norm_inv,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    push_cast
    exact inv_le_one_of_one_le₀ (by linarith)
  have hc := (goodNum (size N m)).product (((goodNum 2).product Series.piGood).inverse
    (by exact_mod_cast (show (2:ℝ) * Real.pi ≠ 0 by positivity)) h)
  have he : Level.denominator N = grid N := rfl
  have hu : (size N m:ℂ) * ((↑(2:ℕ):ℂ)*(Real.pi:ℂ))⁻¹ = (factor N m:ℂ)⁻¹ := by
    unfold size factor
    rw [he,← div_eq_mul_inv,Complex.ofReal_div,inv_div]
    push_cast
    rfl
  rw [← hu]
  exact hc


theorem seedGood (N m b : ℕ) (hd : d = 1 ∨ d = 2) :
    ‖unpack (b+2) (choose (prepare N m b) d) - ((factor N m:ℂ)⁻¹)^d‖ ≤ stepSize (b+2) := by
  have h := twiceGood (baseGood N m) (b+2)
  rcases hd with rfl|rfl
  · simpa only [choose,prepare,ite_true,pow_one] using h.1
  · exact h.2

end Rectangles.Analysis.Digits.Fast.Center
