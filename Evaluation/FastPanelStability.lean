import FastPanelCaps

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

variable {a v : ℕ → ℂ} {e : ℝ} {B : ℕ}

theorem changed (h : ∀ i < d, ‖a i - v i‖ ≤ e) (hz : ‖z‖ ≤ 1) :
    ‖evaluate d a z - evaluate d v z‖ ≤ d*e := by
  unfold evaluate
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ range d, e := by
      apply norm_sum_le_of_le
      intro i hi
      rw [← sub_mul,norm_mul,norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans
        (h i (mem_range.mp hi))
    _ = _ := by simp

theorem unitStep (B : ℕ) : stepSize B ≤ 1 := by
  unfold stepSize
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem finer {A : ℕ} (h : A ≤ B) : stepSize B ≤ stepSize A :=
  (inv_le_inv₀ (by positivity : 0 < (2:ℝ)^B) (by positivity : 0 < (2:ℝ)^A)).mpr
    (pow_le_pow_right₀ (by norm_num) h)

theorem scaled {h r : ℕ} (hn : h ≤ 2^r) (hb : B+r+2 ≤ k) :
    (h:ℝ) * stepSize k ≤ stepSize B/4 := by
  refine (mul_le_mul_of_nonneg_left (finer hb) (Nat.cast_nonneg h)).trans ?_
  rw [Nat.add_assoc]
  exact precisionStep B (r+2) h (by rw [pow_add]; omega)

theorem powerStep (B k : ℕ) : stepSize B ^ k = stepSize (B*k) := by
  simp only [stepSize,pow_mul,inv_pow]

theorem smallGap (hn : 0 < N) (h : N.sqrt * ‖z‖ ≤ stepSize B) : ‖z‖ ≤ 1 := by
  have hp : (1:ℝ) ≤ N.sqrt := by exact_mod_cast Nat.sqrt_pos.mpr hn
  exact (le_mul_of_one_le_left (norm_nonneg _) hp).trans (h.trans (unitStep B))

def terms (g : ℕ) := 10*g+6
def places (N g : ℕ) := g*precision N + extra (terms g)

theorem sufficient (hn : 2^32 ≤ N) (g : ℕ) :
    g*precision N + 5*share N + 2 ≤ coarse N * terms g := by
  have hp : 33 ≤ precision N := by
    have h : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide : 1 < 2) _
    by_contra! h'
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : precision N ≤ 32)
    omega
  have hc : 2 ≤ share N := by unfold share; omega
  have h := Nat.mul_le_mul_left g (shareCover N)
  unfold coarse terms
  nlinarith only [h,hc]

end Rectangles.Analysis.Digits.Fast.Panel
