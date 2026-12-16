import FastPanelShare

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

def siteBase : ℕ := (2*89+1)*(26*82+1)
def siteFactor (k : ℕ) := siteBase * 10^k * ((k+2).factorial * 2^(k+2)) * 1024

theorem dimension (N t : ℕ) : sites N t ≤ siteBase * share N ^ 2 * (2^t)^2 := by
  have hp := sharePos N
  have h := shareCover N
  have h1 : spanP N ≤ 82*share N := by unfold spanP; omega
  have h2 : pace N ≤ 89*share N := by unfold pace; omega
  have hu : 1 ≤ share N*2^t := by exact Nat.one_le_of_lt (by positivity)
  refine (sitesBound N t).trans ?_
  exact (Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h2)) hu)
    (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 26 h1)) hu)).trans_eq
      (by unfold siteBase; ring)

theorem cost (N k t u : ℕ) (h : 2*t+u ≤ 9*share N) :
    sites N t * (precision N)^k * 2^u ≤ siteFactor k * (N+1) := by
  have hf : 2^(share N) * (2^t)^2 * 2^u ≤ 1024*(N+1) := by
    rw [← pow_mul,← pow_add,← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
      share N + t*2 + u ≤ 10*share N)).trans (above N)
  calc
    _ ≤ (siteBase * share N ^ 2 * (2^t)^2) * (10*share N)^k * 2^u := by
      have hh := dimension N t
      have hg := shareCover N
      gcongr
    _ = siteBase * 10^k * share N^(k+2) * ((2^t)^2 * 2^u) := by ring
    _ ≤ siteBase * 10^k * ((k+2).factorial * 2^(k+2) * 2^(share N)) *
        ((2^t)^2 * 2^u) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (polynomial _ _))
    _ = siteBase * 10^k * ((k+2).factorial*2^(k+2)) *
        (2^(share N) * (2^t)^2 * 2^u) := by ring
    _ ≤ _ := by
      unfold siteFactor
      rw [Nat.mul_assoc _ 1024]
      exact Nat.mul_le_mul_left _ hf

theorem coarseBound (N k : ℕ) :
    sites N (coarse N) * (precision N)^k * N.sqrt ≤ siteFactor k * (N+1) :=
  (Nat.mul_le_mul_left _ (smallRoot N)).trans (cost N k _ _ (by unfold coarse; omega))

theorem fineBound (N k : ℕ) :
    sites N (fine N) * (precision N)^k ≤ siteFactor k * (N+1) := by
  simpa only [pow_zero,mul_one] using cost N k (fine N) 0 (by unfold fine; omega)

end Rectangles.Analysis.Digits.Fast.Panel
