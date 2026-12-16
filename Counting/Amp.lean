import Radix
noncomputable section
namespace Rectangles.Analysis.Safe
open Real Poles Finset
set_option maxHeartbeats 1000000

private theorem indexBound {M : ℝ} (hm : 0 < M) {p : ℝ} (hp : 0 < p) (k : ℕ) :
    (k:ℝ) ≤ (3*M/(4*p))*exp (p*k/(2*M)) := by
  let u := p*k/(2*M)
  have he : 8/3*u ≤ exp u :=
    (mul_le_mul_of_nonneg_right (by linarith only [exp_one_gt_d9] : (8:ℝ)/3 ≤ exp 1)
      (by unfold u; positivity : 0 ≤ u)).trans exp_one_mul_le_exp
  calc
    _ = (3*M/(4*p))*(8/3*u) := by unfold u; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

private theorem logBound {M : ℝ} (hm : 0 < M) {P : ℕ}
    (hu : M ≤ 2^(P+1)) (k : ℕ) :
    log (2*(k:ℝ)) ≤ 7/10*((P:ℝ)+2)*exp (k/M) := by
  by_cases hk : k = 0
  · simp only [hk,Nat.cast_zero,mul_zero,log_zero]; positivity
  have hh : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have he := log_le_log (by positivity : 0 < 2*M)
    (show 2*M ≤ 2^(P+2) by rw [pow_succ _ (P+1),mul_comm 2 M]; gcongr)
  rw [Real.log_pow] at he
  push_cast at he
  have hd : log (2*M) ≤ (7/10)*((P:ℝ)+2) := by
    refine he.trans ?_
    rw [mul_comm (7/10:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith only [log_two_lt_d9]) (by positivity)
  have hr := Real.log_le_sub_one_of_pos (by positivity : 0 < (k:ℝ)/M)
  rw [show 2*(k:ℝ) = 2*M*(k/M) by field_simp, Real.log_mul (by positivity) (by positivity)]
  have hw : (1:ℝ) ≤ 7/10*((P:ℝ)+2) := by linarith [Nat.cast_nonneg (α := ℝ) P]
  have hz := mul_le_mul_of_nonneg_left (add_one_le_exp ((k:ℝ)/M))
    (by positivity : 0 ≤ 7/10*((P:ℝ)+2))
  rw [mul_add,mul_one,add_comm] at hz
  exact (add_le_add hd (show log (k/M) ≤ 7/10*((P:ℝ)+2)*(k/M) from
    (hr.trans (by linarith : (k:ℝ)/M-1 ≤ k/M)).trans
      (le_mul_of_one_le_left (by positivity) hw))).trans hz

private theorem damp {M P : ℕ} (hm : 0 < M) (k : ℕ) :
    exp (((P:ℝ)+2)*k/(2*M))^2 * exp ((k:ℝ)/M)^3 * radius M (P+32) ^ k ≤
      exp (-((P:ℝ)+2)/(3*M))^k := by
  unfold radius
  rw [← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  push_cast
  have h : 0 < (M:ℝ) := by exact_mod_cast hm
  have hp : 12*((P:ℝ)+2)+27 ≤ 2*π*(2*((P:ℝ)+32)+5) := by
    nlinarith only [pi_gt_d4, Nat.cast_nonneg (α := ℝ) P]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) k)]

private theorem geo {M p : ℝ} (hm : 0 < M) (hp : 0 < p) (hc : 3*p ≤ 4*M) :
    (1-exp (-p/(3*M)))⁻¹ ≤ 13*M/(3*p) := by
  have h : exp (-p/(3*M)) ≤ 3*M/(3*M+p) := by
    rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    calc
      _ = (p/(3*M)+1)*(3*M/(3*M+p)) := by field_simp; ring
      _ ≤ _ := by rw [mul_comm (p/(3*M)+1)]; exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity)
  have ht := exp_lt_one_iff.mpr (show -p/(3*M) < 0 by
    exact div_neg_of_neg_of_pos (by linarith) (by positivity))
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-exp (-p/(3*M)))]
  calc
    _ = (1-3*M/(3*M+p))*((3*M+p)/p) := by field_simp; ring
    _ ≤ _ := by
      rw [mul_comm (1-3*M/(3*M+p))]
      exact mul_le_mul (by field_simp; linarith) (by linarith)
        (by rw [sub_nonneg,div_le_iff₀ (by positivity)]; linarith) (by positivity)

theorem seriesBound {M P : ℕ} (hm : 0 < M) (hu : M ≤ 2^(P+1)) (hc : 3*(P+2) ≤ 4*M)
    {a : ℕ → ℂ} (ha : growth 8 a) (s : ℕ) :
    ‖sample a (radius M (P+32)) (root M) s‖ ≤ 7*(M:ℝ)^3 := by
  let p := (P:ℝ)+2
  let t := exp (-p/(3*M))
  have hp : 0 < p := by unfold p; positivity
  have h : 0 < (M:ℝ) := by exact_mod_cast hm
  have hh : 3*p ≤ 4*(M:ℝ) := by unfold p; exact_mod_cast hc
  have ht : 0 < t := exp_pos _
  have lt1 : t < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) (by positivity))
  let C := 8*(3*(M:ℝ)/(4*p))^2*(7/10*p)^3
  have hc' : 0 ≤ C := by unfold C; positivity
  have hr := (radiusUnit M (P+32) hm).1
  unfold sample
  refine (tsum_of_norm_bounded ((hasSum_geometric_of_lt_one ht.le lt1).mul_left C) ?_).trans ?_
  · intro k
    rw [norm_mul,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
      norm_pow,(primitiveRoot hm).norm'_eq_one hm.ne',one_pow,mul_one]
    have hn : 0 ≤ log (2*(k:ℝ)) := by
      by_cases hk : k = 0
      · simp [hk]
      exact log_nonneg (by exact_mod_cast (show 1 ≤ 2*k by omega))
    have hj := indexBound h hp k
    have hl := logBound h (P:=P) (by exact_mod_cast hu) k
    change log (2*(k:ℝ)) ≤ 7/10*p*exp (k/M) at hl
    have hb := mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) hj 2) (by norm_num : (0:ℝ) ≤ 8))
      (pow_le_pow_left₀ hn hl 3) (by positivity) (by positivity)
    refine (mul_le_mul_of_nonneg_right ((ha k).trans hb) (pow_nonneg hr.le _)).trans ?_
    have he := mul_le_mul_of_nonneg_left (damp (P:=P) hm k) hc'
    exact le_trans (by unfold C p; ring_nf; exact le_rfl) he
  · refine (mul_le_mul_of_nonneg_left (geo h hp hh) hc').trans ?_
    unfold C
    field_simp
    nlinarith [show 0 ≤ (M:ℝ)^3 by positivity]

theorem pointBound {N : ℕ} (hN : 2 ≤ N) (s : ℕ) :
    ‖prunedData N s‖ ≤ 15*(grid N:ℝ)^3 := by
  have hm : 0 < grid N := by have := (gridBounds N hN).1; omega
  have h1 := one_le_pow₀ (n := 3) (show (1:ℝ) ≤ grid N by exact_mod_cast hm)
  have he (w : Bool) : ‖pruned N w s‖ ≤ 1/2 + 7*(grid N:ℝ)^3 := by
    have hh : ‖safeValues N w s‖ ≤ 7*(grid N:ℝ)^3 := by
      rw [safeValueSeries hN]
      have hb : grid N ≤ 2^(precision N+1) := by
        have h : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide : 1 < 2) _
        apply Nat.pow_le_pow_right (by decide)
        apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
        rw [pow_succ]
        omega
      have he : precision N ≤ N := by
        apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
        clear h1 hm hb
        induction N, hN using Nat.le_induction with
        | base => decide
        | succ k hk ih => rw [pow_succ]; omega
      have hc : 3*(precision N+2) ≤ 4*grid N := by
        have := (gridAll N).2
        omega
      exact seriesBound hm hb hc (actualGrowth N (by omega) w) s
    have hx := norm_add_le (pruned N w s - safeValues N w s) (safeValues N w s)
    rw [sub_add_cancel] at hx
    exact hx.trans (add_le_add ((omittedLayer hN s w).trans (by linarith [placesStep N])) hh)
  rw [prunedData,pack]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one]
  linarith only [he false,he true,h1]
end Rectangles.Analysis.Safe
