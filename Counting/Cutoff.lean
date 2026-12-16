import Sharing

noncomputable section
namespace Rectangles.Analysis
open Finset Real Filter Geometry Poles

/-- A tail majorant for the fifth moment in the aliasing bound. -/
def majorant (k : ℕ) : ℝ :=
  (2*(k:ℝ)^5 + 20*(k:ℝ)^4 + 120*(k:ℝ)^3 + 520*(k:ℝ)^2 + 1500*k + 2164)*(1/2:ℝ)^k

theorem geomMassBound : geomMass ≤ 2164 := by
  have hd (k : ℕ) : geomWeight k = majorant k - majorant (k+1) := by
    simp only [geomWeight,majorant,pow_succ (1/2:ℝ),Nat.cast_add,Nat.cast_one]
    ring
  apply le_of_tendsto' geomSummable.hasSum.tendsto_sum_nat
  intro n
  simp_rw [hd]
  rw [sum_range_sub',show majorant 0 = 2164 by norm_num [majorant]]
  exact sub_le_self _ (by unfold majorant; positivity)

theorem gammaLower : 14/1000 ≤ gamma-2 := by
  have hp : 0 < 9 * log 2 := by linarith [log_two_gt_d9]
  rw [le_sub_iff_add_le,gamma,le_div_iff₀ hp]
  linarith only [pi_gt_d4,log_two_lt_d9]

theorem expLower (n : ℕ) : (27/10 : ℝ)^n ≤ exp n := by
  have h : (27/10 : ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
  simpa only [← exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) h n

/-- A conservative sufficient cutoff, chosen for a simple proof. -/
def provenCut : ℕ := 2^8192

theorem cutoffBase : 2^256 ≤ provenCut :=
  pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by decide : 256 ≤ 8192)

theorem cutoffLog {N : ℕ} (hN : provenCut ≤ N) : 5600 ≤ log N := by
  have hh : (2:ℝ)^(8192:ℕ) ≤ N := by unfold provenCut at hN; exact_mod_cast hN
  have h := log_le_log (by positivity) hh
  rw [log_pow] at h
  norm_num at h
  linarith only [h,log_two_gt_d9]

theorem savingSmall {x : ℝ} (hx : 5600 ≤ x) :
    10560 * exp 14 * x / exp (x * (7/1000)) < 1/8 := by
  have hp : 0 < x := by linarith
  have ht : 8*10560*1000 < exp 19 := by
    have h := expLower 19
    norm_num at h
    linarith only [h]
  rw [div_lt_iff₀ (exp_pos _)]
  calc
    _ = 1/8 * (exp 14 * (8*10560*1000) * (x/1000)) := by ring
    _ < 1/8 * (exp 14 * exp 19 * exp (x/1000)) := by
      have hh : x/1000 < exp (x/1000) := by linarith only [add_one_le_exp (x/1000)]
      gcongr
    _ ≤ _ := by
      rw [← exp_add,← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)

theorem budgetSmall {x : ℝ} (hx : 5600 ≤ x) :
    (3125*8*geomMass)*x^3 / exp (x*(gamma-2)) < 1/16 := by
  have hp : 0 < x := by linarith
  have ht : 16*3125*8*geomMass*1000^3 < exp 60 := by
    have h := expLower 60
    norm_num at h
    linarith only [h,geomMassBound]
  rw [div_lt_iff₀ (exp_pos _)]
  calc
    _ = 1/16 * (16*3125*8*geomMass*1000^3 * (x/1000)^3) := by ring
    _ < 1/16 * (exp 60 * exp (x/1000)^3) := by
      have hh : x/1000 ≤ exp (x/1000) := by linarith only [add_one_le_exp (x/1000)]
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right ht (by positivity) |>.trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 3) (exp_pos _).le))
        (by norm_num)
    _ ≤ _ := by
      rw [← exp_nat_mul,← exp_add]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [exp_le_exp]
      norm_num
      linarith only [hx,mul_le_mul_of_nonneg_left gammaLower hp.le]

theorem explicitMargin {N : ℕ} (hN : provenCut ≤ N) : analyticError N < 1/4 := by
  have hp : 0 < (N:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by unfold provenCut; positivity : 0 < provenCut) hN
  have h := cutoffLog hN
  rw [analyticError,saving,budget,rpow_def_of_pos hp,rpow_def_of_pos hp]
  linarith only [savingSmall h,budgetSmall h]

theorem explicitRecovery {N : ℕ} (hN : provenCut ≤ N)
    (S U Z : ℕ → ℂ) (test : ∀ k, 0 < k → k ≤ N → numericalError N S U Z k ≤ 1/4)
    {n : ℕ} (hn : n ≤ N) : countFrom N Z n = ((rectangles n).card : ℤ) := by
  refine (activeCertificate (cutoffBase.trans hN) S U Z ?_ n hn).trans (formulaCounts hn)
  intro k hk hkN
  linarith only [test k hk hkN,explicitMargin hN]

def roundedMain (N : ℕ) (S : ℕ → ℂ) (k : ℕ) := quant (bits N) (S k)
def roundedResult (N : ℕ) (S : ℕ → ℂ) (k : ℕ) :=
  quant (bits N) (roundedMain N S k + transform N (sampleQ N) k)

/-- An additional 1/16 of uniform error is available for approximating
    the rational part before quantization. -/
theorem approximateCounts {N : ℕ} (hN : provenCut ≤ N) (S : ℕ → ℂ)
    (hs : ∀ k, 0 < k → k ≤ N → ‖S k - jointMain N k‖ ≤ 1/16)
    {n : ℕ} (hn : n ≤ N) :
    countFrom N (roundedResult N S) n = ((rectangles n).card : ℤ) := by
  have hh := cutoffBase.trans hN
  have h2 : 2 ≤ N := by omega
  apply explicitRecovery hN (roundedMain N S) (sampleQ N) _ _ hn
  intro k hk hkN
  have hb (z : ℂ) := (quantBound (bits N) z).trans (smallStep h2)
  have he := hs k hk hkN
  rw [jointMainEq,mainPolesEq] at he
  have hm := (norm_sub_le_norm_sub_add_norm_sub (roundedMain N S k) (S k) (mainValue N k)).trans
    (add_le_add (hb _) he)
  exact (add_le_add (add_le_add (hb _) hm) (quantSample h2)).trans_eq (by norm_num)

theorem sharedCounts {N n : ℕ} (hN : provenCut ≤ N) (hn : n ≤ N) :
    countFrom N (roundedResult N (jointMain N)) n = ((rectangles n).card : ℤ) :=
  approximateCounts hN _ (by intros; simp) hn

def totalCount (N n : ℕ) :=
  if provenCut ≤ N then countFrom N (roundedResult N (jointMain N)) n
  else output N 1 (exactS (fun _ => 1)) (exactE (Nat.sqrt N) 1 (fun _ => 1)) n

/-- All sizes, with a specific cutoff and no numerical hypothesis.
    The two nonuniform Fourier sums and the interval sums are exact. -/
theorem totalCountCorrect {N n : ℕ} (hn : n ≤ N) :
    totalCount N n = ((rectangles n).card : ℤ) := by
  unfold totalCount
  split
  · exact sharedCounts (by assumption) hn
  · exact exactCount N n hn

#print axioms explicitMargin
#print axioms approximateCounts
#print axioms totalCountCorrect
end Rectangles.Analysis
