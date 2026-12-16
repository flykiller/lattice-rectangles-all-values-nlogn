import DigitBasePoint
import DigitSum
import DigitPhase
import UniformGuard

namespace Rectangles.Analysis.Digits
open Line Line.Fixed Safe Seeds Poles
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def pointPower (N s j : ℕ) := power (pointCode N s) j
def gCode (N s j : ℕ) := geomAt (2*N) (pointPower N s j)
def mCode (N s j : ℕ) := momentAt (2*N) (pointPower N s j)

noncomputable section
variable {N s j : ℕ}

theorem pointKernels (hn : 2 ≤ N) (s : ℕ) (hj : 0 < j) :
    Good (gCode N s j) (geom (safePoint N s^j)) ∧
    Good (mCode N s j) (moment (safePoint N s^j)) := by
  obtain ⟨he,hu⟩ := pointNorm hn s
  have ht := he.trans_lt hu
  have hp := pow_lt_one₀ (norm_nonneg _) ht hj.ne'
  have hv : ‖safePoint N s^j‖ < 1 := by rwa [norm_pow]
  have hx : safePoint N s^j ≠ 1 := by intro h; rw [h,norm_one] at hv; exact hv.false
  apply ((pointGood hn s).pow ht.le j).kernel hx
  have hr : 1-boosted N^j ≤ ‖1-safePoint N s^j‖ := by
    simpa only [norm_one,norm_pow,he] using norm_sub_norm_le (1:ℂ) (safePoint N s^j)
  rw [norm_inv,Nat.cast_mul,Nat.cast_ofNat]
  rw [he] at hp
  exact (inv_anti₀ (sub_pos.mpr hp) hr).trans (capSize hn hj).2

end
end Rectangles.Analysis.Digits
