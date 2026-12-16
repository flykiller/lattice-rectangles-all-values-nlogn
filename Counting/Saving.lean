import Omission

noncomputable section
namespace Rectangles.Analysis
open Real Filter
open scoped Topology

theorem upperPrecision {N : ℕ} (hn : 2 ≤ N) :
    precision N * log 2 ≤ log N + 2*log 2 := by
  have he := Nat.pow_pred_clog_lt_self 2 (show 1 < N+2 by omega)
  have hp := Nat.clog_pos (by decide : 1 < 2) (show 2 ≤ N+2 by omega)
  have h : 2^(precision N) ≤ 2^2*N := by
    have hh : 2^(precision N) = 2^(Nat.clog 2 (N+2)).pred * 2 := by
      rw [← pow_succ]; exact congrArg (fun t : ℕ => 2^t) (Nat.succ_pred_eq_of_pos hp).symm
    omega
  have he' := log_le_log (by positivity : 0 < (2:ℝ)^precision N)
    (by exact_mod_cast h : (2:ℝ)^precision N ≤ 2^2*N)
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [log_pow,log_mul (by norm_num) hn0.ne',log_pow] at he'
  norm_num at he'
  linarith

theorem scalePrecision {N : ℕ} (hn : 2 ≤ N) :
    (precision N : ℝ) ≤ 5 * log N := by
  have hl := log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hn : (2:ℝ) ≤ N)
  have he := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) (precision N))
  linarith only [he,hl,log_two_gt_d9,upperPrecision hn]

theorem amplification {N : ℕ} (hn : 2 ≤ N) :
    (rad N ^ N)⁻¹ ≤ exp 7 * (N:ℝ)^(gamma * ratio N) := by
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have he : log 2 * gamma = 4*π/9 := by
    have h : log 2 ≠ 0 := by linarith [log_two_gt_d9]
    unfold gamma
    field_simp
  have hb : 2*π*(2*precision N+5)/9 ≤ gamma*log N+7 := by
    have hg : 0 ≤ gamma := by linarith [gammaBounds.1]
    have h := mul_le_mul_of_nonneg_right (upperPrecision hn) hg
    rw [mul_assoc,he,add_mul,mul_assoc (2:ℝ),he] at h
    linarith only [h,pi_lt_d4]
  obtain ⟨hl,hu⟩ := ratioBounds N hn
  rw [rad,radius,← exp_nat_mul,← exp_neg,rpow_def_of_pos hn0,← exp_add,exp_le_exp]
  have hid : -((N : ℝ)*(-2*π*(2*precision N+5)/(9*grid N))) =
      2*π*(2*precision N+5)/9 * ratio N := by unfold ratio; ring
  rw [hid]
  linarith only [mul_le_mul_of_nonneg_right hb hl,hu]

def saving (N : ℕ) := 10560 * exp 14 * log N / (N : ℝ)^(7/1000 : ℝ)

theorem powerK {N : ℕ} (hn : 0 < N) : (Nat.sqrt N : ℝ)^3 * N ≤ (N:ℝ)^(5/2:ℝ) := by
  have h1 : (Nat.sqrt N : ℝ)*Nat.sqrt N ≤ N := by exact_mod_cast Nat.sqrt_le N
  have h2 : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by positivity) (by positivity),sq]
    exact h1
  calc
    _ ≤ Real.sqrt N ^ 3 * N := by gcongr
    _ = _ := by
      rw [Real.sqrt_eq_rpow,← rpow_mul_natCast (Nat.cast_nonneg N)]
      conv => lhs; rhs; rw [← rpow_one (N:ℝ)]
      rw [← rpow_add (by positivity)]
      norm_num

theorem omissionBound {N : ℕ} (hN : 2^256 ≤ N) :
    (rad N^N)⁻¹ * meanNorm (grid N) (fun s => sparseData N s - data N s) ≤ saving N := by
  have hn : 2 ≤ N := by omega
  have hp : 0 < N := by omega
  have hr : 0 < rad N := (radiusUnit _ _ (by have := (gridBounds N hn).1; omega : 0 < grid N)).1
  have hd : 0 ≤ decay N := by unfold decay; positivity
  have hl : 0 ≤ log N := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  obtain ⟨hx,hy⟩ := ratioBounds N hn
  have hpow := rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
    (omissionMargin _ hx hy).le
  have hm : 0 ≤ meanNorm (grid N) (fun s => sparseData N s - data N s) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)
  refine (mul_le_mul (amplification hn) (meanOmission hN) hm (by positivity)).trans ?_
  rw [mul_assoc (528*decay N)]
  calc
    _ ≤ exp 7 * (N:ℝ)^(gamma*ratio N) *
        (528*decay N * (N:ℝ)^(5/2:ℝ) * (5*log N)) := by
      gcongr
      · exact powerK hp
      · exact scalePrecision hn
    _ = 10560 * exp 14 * log N * (N:ℝ)^(5/2+gamma*ratio N-alpha (ratio N)) := by
      unfold decay
      rw [sub_eq_add_neg, rpow_add (by positivity),rpow_add (by positivity),
        show exp 14 = exp 7 * exp 7 by rw [← exp_add]; norm_num]
      ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 10560 * exp 14 * log N)).trans_eq ?_
      rw [saving,show (-7/1000:ℝ) = -(7/1000) by ring,Real.rpow_neg (by positivity)]
      ring

theorem savingLimit : Tendsto saving atTop (𝓝 0) := by
  have ht := ((isLittleO_log_rpow_rpow_atTop 1
    (show (0:ℝ) < 7/1000 by norm_num)).tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def,Real.rpow_one,mul_zero,← mul_div_assoc] using!
    ht.const_mul (10560 * exp 14)

#print axioms omissionBound
#print axioms savingLimit
end Rectangles.Analysis
