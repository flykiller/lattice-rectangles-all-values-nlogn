import TotalMass
noncomputable section
namespace Rectangles.Analysis.Spread
open Real Finset Poles Counts

theorem logQuotient {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    log x ≤ 2*(x-1)/(x+1) := by
  let f := fun y : ℝ => log y - 2*(y-1)/(y+1)
  have he (y : ℝ) (hy : 0 < y) : HasDerivAt f ((y-1)^2/(y*(y+1)^2)) y := by
    have h := (hasDerivAt_log hy.ne').sub
      ((((hasDerivAt_id' y).sub_const 1).const_mul 2).div
        ((hasDerivAt_id' y).add_const 1) (by positivity))
    convert h using 1
    field_simp
    ring
  have hm : MonotoneOn f (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun y hy => (he y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (he y (interior_subset hy)).differentiableAt.differentiableWithinAt
    intro y hy
    have hy' : 0 < y := interior_subset hy
    rw [(he y hy').deriv]; positivity
  have h := hm hx (show (1:ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by norm_num)) hu
  simpa [f,sub_nonpos] using h

theorem piRate : 93/100 ≤ log (8/π) := by
  have he : exp (93/100) < 2541/1000 := by
    rw [show (93:ℝ)/100 = 1-7/100 by norm_num,exp_sub,div_lt_iff₀ (exp_pos _)]
    linarith only [exp_one_lt_d9,add_one_le_exp (7/100)]
  rw [le_log_iff_exp_le (by positivity),le_div_iff₀ pi_pos]
  linarith only [mul_le_mul_of_nonneg_right he.le pi_pos.le,pi_lt_d4]

/-- A rational lower bound that holds for every amount of padding. -/
theorem fillRate {x : ℝ} (hx : 1/2 < x) (hu : x ≤ 1) :
    4*(2011/1000)*log 2 ≤ (1+5*x)*(-log (π*x/8)) := by
  have hp : 0 < x := by linarith
  have he : -log (π*x/8) = log (8/π) - log x := by
    rw [log_div (by positivity) (by norm_num),log_mul pi_pos.ne' hp.ne',
      log_div (by norm_num) pi_pos.ne']
    ring
  rw [he]
  refine le_trans (b := (1+5*x)*(93/100 - 2*(x-1)/(x+1))) ?_
    (mul_le_mul_of_nonneg_left (sub_le_sub piRate (logQuotient hp hu)) (by positivity))
  refine le_trans (b := 558/100) (by linarith only [log_two_lt_d9]) ?_
  rw [sub_div' (by positivity : x+1 ≠ 0),← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ 535*x-265)]

theorem phaseRate {N : ℕ} (hN : 2 ≤ N) :
    phaseBound N ≤ 10*log N*exp (-(2011/1000)*log N) := by
  obtain ⟨hl,hu⟩ := fillBounds hN
  have hx : 0 < fill N := by linarith
  have hπ : 0 < π*fill N/8 := by positivity
  have ha : 0 ≤ -log (π*fill N/8) :=
    neg_nonneg.mpr (log_nonpos hπ.le (by linarith only [mul_le_mul_of_nonneg_left hu pi_pos.le,pi_lt_d4]))
  have h1 : log N ≤ precision N * log 2 := by
    have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [← log_pow]
    apply log_le_log hn
    exact_mod_cast (le_trans (Nat.le_add_right N 2) (Nat.le_pow_clog (by decide : 1 < 2) (N+2)))
  have ht : (1+5*fill N)*precision N/8 ≤ (width N:ℝ) := Nat.le_ceil _
  have he : (π*fill N/8)^(2*width N) ≤ exp (-(2011/1000)*log N) := by
    rw [← exp_log (pow_pos hπ (2*width N)),exp_le_exp,log_pow]
    push_cast
    linarith only [h1,mul_le_mul_of_nonneg_right ht ha,mul_le_mul_of_nonneg_left
      (fillRate hl hu) (Nat.cast_nonneg (α := ℝ) (precision N))]
  have hl' : (width N:ℝ) ≤ precision N := by exact_mod_cast (widthBounds hN).2
  exact mul_le_mul (by linarith only [hl',scalePrecision hN]) he (by positivity)
    (by linarith only [scalePrecision hN,Nat.cast_nonneg (α := ℝ) (precision N)])

#print axioms phaseRate
end Rectangles.Analysis.Spread
