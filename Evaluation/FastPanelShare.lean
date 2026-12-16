import FastPanelSide

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

def share (N : ℕ) := (precision N+9)/10
def coarse (N : ℕ) := share N
def fine (N : ℕ) := 2 * share N

theorem sharePos (N : ℕ) : 0 < share N := by
  have hp : 0 < precision N := Nat.clog_pos (by decide) (by omega)
  unfold share
  omega
theorem shareCover (N : ℕ) : precision N ≤ 10*share N := by unfold share; omega
theorem shareCap (N : ℕ) : 10*share N ≤ precision N + 9 := by unfold share; omega

theorem below (N : ℕ) : N+2 ≤ 2^(10*share N) :=
  (Nat.le_pow_clog (by decide : 1 < 2) (N+2)).trans
    (Nat.pow_le_pow_right (by decide) (shareCover N))

theorem above (N : ℕ) : 2^(10*share N) ≤ 1024*(N+1) := by
  have h := Nat.pow_pred_clog_lt_self 2 (show 1 < N+2 by omega)
  change 2^(precision N).pred < N+2 at h
  have h' : 10*share N ≤ (precision N).pred + 10 := by
    rw [Nat.pred_eq_sub_one]
    have := shareCap N
    omega
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) h').trans
  rw [pow_add]
  omega

theorem smallRoot (N : ℕ) : N.sqrt ≤ 2^(5*share N) := by
  have ht : N.sqrt ^ 2 ≤ (2^(5*share N))^2 := by
    rw [← pow_mul,show 5*share N*2 = 10*share N by omega]
    exact (Nat.sqrt_le' N).trans ((Nat.le_add_right _ _).trans (below N))
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp ht

theorem polynomial (n k : ℕ) : n^k ≤ k.factorial * 2^k * 2^n := by
  calc
    _ ≤ (n+1).ascFactorial k := by
      have he : n^k = ∏ _i ∈ range k, n := by simp
      rw [Nat.ascFactorial_eq_prod_range,he]
      apply Finset.prod_le_prod
      intro i _
      omega
    _ = k.factorial * (n+k).choose k := Nat.ascFactorial_eq_factorial_mul_choose n k
    _ ≤ k.factorial * 2^(n+k) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = _ := by rw [pow_add]; ring

end Rectangles.Analysis.Digits.Fast.Panel
