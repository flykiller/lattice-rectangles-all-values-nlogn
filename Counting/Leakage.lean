import Fourier
import Radius

noncomputable section
namespace Rectangles.Analysis
open Real Filter
open scoped Topology

/-- A uniform form of the coefficient estimate in Lemma 3.1. -/
def growth (C : ℝ) (a : ℕ → ℂ) :=
  ∀ k : ℕ, ‖a k‖ ≤ C * (k : ℝ)^2 * log (2 * k)^3

variable {C r : ℝ} {a : ℕ → ℂ} {n N M P : ℕ}

theorem absolute (hc : 0 ≤ C) (ha : growth C a) (hr : 0 < r) (hr1 : r < 1) :
    Summable fun k => ‖a k‖ * r^k := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one 5
    (show ‖r‖ < 1 by simpa [Real.norm_eq_abs,abs_of_pos hr] using hr1)
  apply Summable.of_nonneg_of_le (fun k => by positivity) _ (hs.mul_left (8*C))
  intro k
  have bound : log (2*k) ≤ 2*(k : ℝ) := by
    by_cases h : k = 0
    · simp [h]
    linarith [log_le_sub_one_of_pos (show 0 < 2*(k : ℝ) by positivity)]
  calc
    _ ≤ C * (k : ℝ)^2 * log (2*k)^3 * r^k := mul_le_mul_of_nonneg_right (ha k) (by positivity)
    _ ≤ C * (k : ℝ)^2 * (2*k : ℝ)^3 * r^k := by
      by_cases h : k = 0
      · simp [h]
      have hlog := log_nonneg (show 1 ≤ 2*(k : ℝ) by
        have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        linarith)
      gcongr
    _ = _ := by ring

def geomWeight (v : ℕ) : ℝ := ((v : ℝ)+1)^5 * (1/2 : ℝ)^v
def geomMass := ∑' v, geomWeight v

theorem geomSummable : Summable geomWeight := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one 5
    (show ‖(1/2 : ℝ)‖ < 1 by norm_num)
  have ht := ((summable_nat_add_iff 1).mpr hs).mul_left 2
  apply ht.congr
  intro v
  unfold geomWeight
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  ring

theorem logAlias {k v : ℕ} (hN : 2 ≤ N) (hk : 0 < k)
    (hu : (k : ℝ) ≤ 5*N*((v : ℝ)+1)) :
    log (2*k) ≤ 5*log N*((v : ℝ)+1) := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' : 0 < (N : ℝ) := by linarith
  have hl : 1 ≤ 5*log N := by linarith [log_two_gt_d9,log_le_log (by norm_num) hn]
  have hp : (10 : ℝ) * N ≤ (N : ℝ)^5 := by
    have h : (2 : ℝ)^4 ≤ (N : ℝ)^4 := by gcongr
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (by linarith) hn'.le
  calc
    _ ≤ log ((N : ℝ)^5 * ((v : ℝ)+1)) := by
      apply log_le_log (by positivity)
      linarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ (v : ℝ)+1 by positivity)]
    _ = 5 * log N + log ((v : ℝ)+1) := by
      rw [log_mul (by positivity) (by positivity),log_pow]
      norm_num
    _ ≤ _ := by
      linarith [log_le_sub_one_of_pos (show 0 < (v : ℝ)+1 by positivity),
        mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) v)]

theorem aliasTerm (hc : 0 ≤ C) (ha : growth C a) (hN : 2 ≤ N)
    (hn : n ≤ N) (hM : N < M) (hu : M ≤ 4*N) (hr : 0 < r)
    (hrM : r^M ≤ 1/2) (v : ℕ) :
    ‖a (n + M*(v+1)) * ((r : ℂ)^M)^(v+1)‖ ≤
      (3125*C * (N : ℝ)^2 * log N ^ 3 * r^M) * geomWeight v := by
  let k := n + M*(v+1)
  have hk : 0 < k := by
    unfold k
    have : 0 < M := by omega
    positivity
  have hnr : (n : ℝ) ≤ N := by exact_mod_cast hn
  have hmr : (M : ℝ) ≤ 4*N := by exact_mod_cast hu
  have hku : (k : ℝ) ≤ 5*N*((v : ℝ)+1) := by
    unfold k
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hmr (Nat.cast_nonneg (α := ℝ) v)]
  have hl := logAlias hN hk hku
  have hl0 := log_nonneg (show 1 ≤ 2*(k : ℝ) by
    have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith)
  have hln := log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  rw [norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
    pow_succ (r^M),mul_comm _ (r^M)]
  calc
    _ ≤ C * (k : ℝ)^2 * log (2*k)^3 * (r^M * (r^M)^v) :=
      mul_le_mul_of_nonneg_right (ha k) (by positivity)
    _ ≤ C * (5*N*((v : ℝ)+1))^2 * (5 * log N * ((v : ℝ)+1))^3 *
        (r^M * (1/2 : ℝ)^v) := by gcongr
    _ = _ := by unfold geomWeight; ring

def budget (C : ℝ) (N : ℕ) := (3125*C*geomMass) * log N ^ 3 / (N : ℝ)^(gamma-2)

theorem leakageBound (hc : 0 ≤ C) (ha : growth C a) (hN : 2 ≤ N)
    (hn : n ≤ N) (hM : N < M) (hu : M ≤ 4*N) (hP : N ≤ 2^P) :
    ‖leakage a M n (radius M P)‖ ≤ budget C N := by
  have hm : 0 < M := by omega
  have hn' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have ht := aliasTerm hc ha hN hn hM hu (radiusUnit M P hm).1 (smallRadius N M P hN hm hP)
  have hl := log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  have hg : 0 ≤ geomMass := tsum_nonneg fun v => by unfold geomWeight; positivity
  refine (tsum_of_norm_bounded (geomSummable.hasSum.mul_left _) ht).trans ?_
  change (3125*C*(N : ℝ)^2*log N ^ 3 * radius M P ^ M) * geomMass ≤ _
  calc
    _ ≤ (3125*C*(N : ℝ)^2*log N ^ 3 * (N : ℝ)^(-gamma)) * geomMass := by
      have := radiusBound N M P (by omega) hm hP
      gcongr
    _ = _ := by
      unfold budget
      rw [Real.rpow_sub hn', Real.rpow_neg hn'.le, show (N : ℝ)^(2 : ℝ) = (N : ℝ)^2 by
          exact_mod_cast Real.rpow_natCast (N : ℝ) 2]
      rw [div_div_eq_mul_div]
      ring

theorem budgetLimit (C : ℝ) : Tendsto (budget C) atTop (𝓝 0) :=
  tailTendsToZero _

#print axioms leakageBound
#print axioms budgetLimit
end Rectangles.Analysis
