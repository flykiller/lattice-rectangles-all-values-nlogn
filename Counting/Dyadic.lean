import Recovery

noncomputable section
namespace Rectangles.Analysis
open Finset Real

/-- Fractional bits for finished values, as in Section 7. -/
def bits (N : ℕ) := 4 + ⌈height N * N / log 2⌉₊
def stepSize (B : ℕ) : ℝ := ((2:ℝ)^B)⁻¹

theorem bitsBound {N : ℕ} (hN : 2 ≤ N) : 4 ≤ bits N ∧ bits N ≤ 2*precision N+9 := by
  have he : height N * N = 2*π * ratio N / 9 * (2 * precision N + 5) := by
    unfold height ratio
    ring
  have hl : 0 < log 2 := by linarith [log_two_gt_d9]
  have hu := (ratioBounds N hN).2
  have hb : 2*π * ratio N / 9 ≤ log 2 := by
    linarith only [mul_le_mul_of_nonneg_left hu pi_pos.le,pi_lt_d4,log_two_gt_d9]
  have hh : ⌈height N * N / log 2⌉₊ ≤ 2*precision N+5 := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ hl,he]
    push_cast
    rw [mul_comm _ (log 2)]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  unfold bits
  omega

theorem smallStep {N : ℕ} (hN : 2 ≤ N) : stepSize (bits N) ≤ 1/16 := by
  have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (bitsBound hN).1
  unfold stepSize
  exact (inv_anti₀ (by positivity) he).trans_eq (by norm_num)

theorem samplePrecision (N : ℕ) :
    (rad N^N)⁻¹ * stepSize (bits N) ≤ 1/16 := by
  let L := ⌈height N*N / log 2⌉₊
  have hl : 0 < log 2 := by linarith [log_two_gt_d9]
  have he : height N*N ≤ L * log 2 := (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have he' := exp_le_exp.mpr he
  rw [exp_nat_mul,exp_log (by norm_num)] at he'
  have hr : rad N = exp (-height N) := by unfold rad radius height; congr 1; ring
  rw [hr,← exp_nat_mul,← exp_neg,show -((N:ℝ) * -height N) = height N*N by ring]
  change _ * ((2:ℝ)^(4+L))⁻¹ ≤ _
  rw [pow_add,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith only [he']

def quantReal (B : ℕ) (x : ℝ) := (round (x*(2:ℝ)^B) : ℝ) / (2:ℝ)^B
def quant (B : ℕ) (z : ℂ) : ℂ := ⟨quantReal B z.re, quantReal B z.im⟩

theorem quantRealBound (B : ℕ) (x : ℝ) :
    |quantReal B x - x| ≤ stepSize B/2 := by
  have hp : (0:ℝ) < 2^B := by positivity
  rw [quantReal,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  rw [show stepSize B / 2 * 2^B = 1/2 by unfold stepSize; field_simp]
  simpa only [abs_sub_comm,mul_comm] using abs_sub_round (x*(2:ℝ)^B)

theorem quantBound (B : ℕ) (z : ℂ) : ‖quant B z - z‖ ≤ stepSize B := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  exact (add_le_add (quantRealBound B z.re) (quantRealBound B z.im)).trans_eq (by ring)

/-- These three quantizers act on completed sample entries, completed
    rational coefficients, and completed transform-plus-addition results. -/
def sampleQ (N s : ℕ) := quant (bits N) (sparseData N s)
def mainQ (N k : ℕ) := quant (bits N) (mainValue N k)
def estimateQ (N k : ℕ) := quant (bits N) (mainQ N k + transform N (sampleQ N) k)

theorem quantSample {N : ℕ} (hN : 2 ≤ N) :
    (rad N^N)⁻¹ * meanNorm (grid N) (fun s => sampleQ N s - sparseData N s) ≤ 1/16 := by
  have hm := (gridBounds N hN).1
  have hm0 : 0 < grid N := by omega
  have hr : 0 < rad N := (radiusUnit _ _ hm0).1
  apply le_trans _ (samplePrecision N)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [meanNorm,div_le_iff₀ (by positivity),mul_comm]
  exact (sum_le_sum (s := range (grid N)) (fun s _ =>
    quantBound (bits N) (sparseData N s))).trans_eq (by simp)

theorem quantError {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    numericalError N (mainQ N) (sampleQ N) (estimateQ N) k ≤ 3/16 := by
  have hb (z : ℂ) := (quantBound (bits N) z).trans (smallStep hN)
  exact (add_le_add (add_le_add (hb _) (hb _)) (quantSample hN)).trans_eq (by norm_num)

theorem dyadicCorrect :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n ≤ N, countFrom N (estimateQ N) n = formula N n := by
  obtain ⟨A,hA⟩ := robustRecovery
  refine ⟨max 2 A,?_⟩
  intro N hN
  exact hA N (by omega) (mainQ N) (sampleQ N) (estimateQ N)
    (fun k _ _ => (quantError (by omega) k).trans (by norm_num))

#print axioms bitsBound
#print axioms samplePrecision
#print axioms dyadicCorrect
end Rectangles.Analysis
