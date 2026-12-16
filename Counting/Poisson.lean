import Packed

noncomputable section
namespace Rectangles.Analysis
open Finset Real

def distPole (t : ℝ) (w : ℂ) := 1 - (t : ℂ) * w

theorem poleNonzero {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1)
    {w : ℂ} (hw : ‖w‖ = 1) : distPole t w ≠ 0 := by
  apply oneSub
  simpa [norm_mul,hw,Real.norm_eq_abs,abs_of_nonneg ht] using ht1

theorem poissonIdentity {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1)
    {w : ℂ} (hw : ‖w‖ = 1) :
    (1-t^2) * (‖distPole t w‖^2)⁻¹ = 2*((distPole t w)⁻¹).re - 1 := by
  have hn := norm_ne_zero_iff.mpr (poleNonzero ht ht1 hw)
  rw [Complex.inv_re,Complex.normSq_eq_norm_sq]
  field_simp
  have hm := Complex.sq_norm w
  rw [hw,Complex.normSq_apply] at hm
  simp [distPole,Complex.sq_norm,Complex.normSq_apply]
  linear_combination -(t^2) * hm

variable {M : ℕ} {w : ℂ} {t : ℝ}

theorem resolvent (hM : 0 < M) (hw : w^M = 1) (hn : ‖w‖ = 1)
    (ht : 0 ≤ t) (ht1 : t < 1) :
    (∑ s ∈ range M, (distPole t (w^s))⁻¹) = (M : ℂ) / ↑(1-t^(orderOf w)) := by
  let L := orderOf w
  have hL : 0 < L := (isOfFinOrder_iff_pow_eq_one.mpr ⟨M,hM,hw⟩).orderOf_pos
  have hp := sub_pos.mpr (pow_lt_one₀ ht ht1 hL.ne')
  have hz : ((1-t^L : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  apply (eq_div_iff hz).mpr
  rw [sum_mul]
  have he (s : ℕ) : (distPole t (w^s))⁻¹ * ↑(1-t^L) =
      ∑ k ∈ range L, (t : ℂ)^k * (w^k)^s := by
    have hu := poleNonzero ht ht1 (show ‖w^s‖ = 1 by rw [norm_pow,hn,one_pow])
    have hd := geom_sum_mul_neg ((t : ℂ)*w^s) L
    rw [mul_pow,← pow_mul,Nat.mul_comm s L,pow_mul,show w^L = 1 from pow_orderOf_eq_one _,
      one_pow,mul_one] at hd
    rw [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,← hd,
      mul_comm _ (1 - (t : ℂ)*w^s)]
    simp only [distPole] at hu ⊢
    rw [← mul_assoc,inv_mul_cancel₀ hu,one_mul]
    apply sum_congr rfl
    intro k _
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm s k]
  simp_rw [he]
  rw [sum_comm,sum_eq_single_of_mem 0 (mem_range.mpr hL)]
  · simp
  intro k hk hk0
  rw [← mul_sum]
  have he1 : w^k ≠ 1 := fun e => not_le.mpr (mem_range.mp hk)
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (orderOf_dvd_iff_pow_eq_one.mpr e))
  have hg := geom_sum_mul (w^k) M
  rw [← pow_mul,mul_comm k M,pow_mul,hw,one_pow,sub_self] at hg
  rw [(mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr he1),mul_zero]

theorem squareMean (hM : 0 < M) (hw : w^M = 1) (hn : ‖w‖ = 1)
    (ht : 0 ≤ t) (ht1 : t < 1) (hl : t^(orderOf w) ≤ 1/2) :
    (∑ s ∈ range M, (‖distPole t (w^s)‖^2)⁻¹) ≤ (M : ℝ) * (3/(1-t)) := by
  have h0 := resolvent hM hw hn ht ht1
  have he := congrArg Complex.re h0
  rw [Complex.re_sum,Complex.div_ofReal_re,Complex.natCast_re] at he
  have hh : (M : ℝ) / (1 - t^orderOf w) ≤ 2*M := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) M)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht1)
  calc
    _ ≤ (1-t^2) * ∑ s ∈ range M, (‖distPole t (w^s)‖^2)⁻¹ := by
      exact mul_le_mul_of_nonneg_right (by nlinarith only [ht,ht1]) (sum_nonneg fun _ _ => inv_nonneg.mpr (sq_nonneg _))
    _ = 2*((M : ℝ)/(1-t^orderOf w)) - M := by
      rw [mul_sum,← he,mul_sum]
      have hp (s : ℕ) := poissonIdentity ht ht1 (show ‖w^s‖ = 1 by rw [norm_pow,hn,one_pow])
      simp_rw [hp]
      simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
    _ ≤ _ := by
      have hh' : 1-t ≠ 0 := by linarith
      rw [show (1-t)*((M : ℝ)*(3/(1-t))) = 3*M by field_simp]
      linarith

def projected (v w : ℂ) (t : ℝ) := ((distPole t w)⁻¹*v).re
def slope (v w : ℂ) (t : ℝ) := (w/(distPole t w)^2*v).re

theorem projectedDeriv {v : ℂ} (ht : 0 ≤ t) (ht1 : t < 1) (hw : ‖w‖ = 1) :
    HasDerivAt (projected v w) (slope v w t) t := by
  have he := ((((hasDerivAt_id' (t : ℂ)).mul_const w).const_sub 1).inv
    (poleNonzero ht ht1 hw)).mul_const v
  simp only [one_mul,neg_neg] at he
  exact he.real_of_complex

theorem slopeBound {v : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (t : ℝ) :
    slope v w t ≤ (‖distPole t w‖^2)⁻¹ := by
  unfold slope
  refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq ?_)
  rw [norm_mul,norm_div,norm_pow,hv,hw,mul_one,one_div]

def auxiliary (M : ℕ) (v : ℕ → ℂ) (w : ℂ) (t : ℝ) : ℝ :=
  -(M*3*log (1-t)) - ∑ s ∈ range M, projected (v s) (w^s) t

theorem auxDeriv (M : ℕ) (v : ℕ → ℂ) (hn : ‖w‖ = 1) (ht : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt (auxiliary M v w)
      ((M : ℝ)*(3/(1-t)) - ∑ s ∈ range M, slope (v s) (w^s) t) t := by
  have h := ((((hasDerivAt_id' t).const_sub 1).log
    (sub_pos.mpr ht1).ne').const_mul ((M : ℝ)*3)).neg
  rw [show -((M : ℝ)*3*(-1/(1-t))) = M*(3/(1-t)) by ring] at h
  exact h.sub (HasDerivAt.fun_sum (fun s _ =>
    projectedDeriv (v := v s) ht ht1 (show ‖w^s‖ = 1 by rw [norm_pow,hn,one_pow])))

theorem linearMean (hM : 0 < M) (hw : w^M = 1) (hn : ‖w‖ = 1)
    (ht : 0 ≤ t) (ht1 : t < 1) (hl : t^(orderOf w) ≤ 1/2) :
    (∑ s ∈ range M, (‖distPole t (w^s)‖)⁻¹) ≤ (M : ℝ)*(1-3*log (1-t)) := by
  let v (s : ℕ) : ℂ := distPole t (w^s) / ↑‖distPole t (w^s)‖
  have hp (s : ℕ) : ‖w^s‖ = 1 := by rw [norm_pow,hn,one_pow]
  have hz (s : ℕ) := poleNonzero ht ht1 (hp s)
  have hv (s : ℕ) : ‖v s‖ = 1 := by
    unfold v
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr (hz s))]
  have hh (x : ℝ) (hx : x ∈ Set.Icc 0 t) := auxDeriv M v hn hx.1 (hx.2.trans_lt ht1)
  have hm : MonotoneOn (auxiliary M v w) (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun x hx => (hh x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hh x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxt : x ∈ Set.Icc 0 t := interior_subset hx
      rw [(hh x hxt).deriv]
      apply sub_nonneg.mpr
      exact (sum_le_sum (fun s _ => slopeBound (hv s) (hp s) x)).trans
        (squareMean hM hw hn hxt.1 (hxt.2.trans_lt ht1)
          ((pow_le_pow_left₀ hxt.1 hxt.2 _).trans hl))
  have he := hm (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  have hb : (∑ s ∈ range M, projected (v s) (w^s) 0) ≤ (M : ℝ) := by
    calc
      _ ≤ ∑ _s ∈ range M, (1 : ℝ) := by
        apply sum_le_sum
        intro s _
        simpa [projected,distPole,hv] using
          (le_abs_self (v s).re).trans ((Complex.abs_re_le_norm _).trans_eq (hv s))
      _ = _ := by simp
  have eq (s : ℕ) : projected (v s) (w^s) t = (‖distPole t (w^s)‖)⁻¹ := by
    unfold projected v
    rw [← mul_div_assoc,inv_mul_cancel₀ (hz s),Complex.div_ofReal_re,Complex.one_re,one_div]
  simp only [auxiliary,eq,sub_zero,log_one,mul_zero] at he
  linarith

theorem radialInv {y : ℝ} (hy : 0 < y) : (1 - exp (-y))⁻¹ ≤ 1 + y⁻¹ := by
  have hp := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hy))
  rw [inv_le_iff_one_le_mul₀ hp,exp_neg]
  have he := add_one_le_exp y
  have he' := exp_pos y
  field_simp
  nlinarith

theorem radiusGap {N b : ℕ} (hN : 2^256 ≤ N) (hb : 0 < b) (hb' : b ≤ 2*Nat.sqrt N) :
    (1 - rad N ^ b)⁻¹ ≤ 5*N/((precision N : ℝ)*b) := by
  have hn : 2 ≤ N := by omega
  have hg := gridBounds N hn
  have hh := large N hN
  have hp : 0 < (precision N : ℝ) := by exact_mod_cast (show 0 < precision N by omega)
  have hg0 : 0 < (grid N : ℝ) := by exact_mod_cast (show 0 < grid N by omega)
  have hg1 : (grid N : ℝ) ≤ 4*N := by exact_mod_cast hg.2.1
  have hpb : (precision N : ℝ)*b ≤ N := by
    have h : precision N * b ≤ Nat.sqrt N * Nat.sqrt N := by
      have := Nat.mul_le_mul_left (precision N) hb'
      rw [← Nat.mul_assoc] at this
      exact this.trans (Nat.mul_le_mul_right _ (by omega))
    exact_mod_cast h.trans (Nat.sqrt_le N)
  let y := (b : ℝ) * (2 * π * (2 * precision N + 5) / (9 * grid N))
  have hy : 0 < y := by unfold y; positivity
  have hr : rad N ^ b = exp (-y) := by
    rw [rad,radius,← exp_nat_mul]
    unfold y
    congr 1
    ring
  rw [hr]
  refine (radialInv hy).trans ?_
  have hi : y⁻¹ ≤ 4*N/((precision N : ℝ)*b) := by
    rw [inv_le_iff_one_le_mul₀ hy]
    unfold y
    field_simp
    have he : 9*(precision N : ℝ) ≤ 2*π*(2*precision N+5) := by
      nlinarith only [pi_gt_d4, hp, mul_le_mul_of_nonneg_right pi_gt_d4.le hp.le]
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) N),
      mul_le_mul_of_nonneg_left hg1 hp.le]
  have he := (le_div_iff₀ (by positivity : 0 < (precision N : ℝ)*b)).mpr
    (by simpa using hpb : (1:ℝ)*(precision N*b) ≤ N)
  rw [mul_div_assoc] at hi ⊢
  linarith

theorem logGap {N b : ℕ} (hN : 2^256 ≤ N) (hb : 0 < b) (hb' : b ≤ 2*Nat.sqrt N) :
    1-3*log (1 - rad N ^ b) ≤ 5*precision N := by
  have hg := gridBounds N (by omega)
  have hu : rad N < 1 := (radiusUnit _ _ (by omega : 0 < grid N)).2
  have hr : 0 < rad N := (radiusUnit _ _ (by omega : 0 < grid N)).1
  have ht := sub_pos.mpr (pow_lt_one₀ hr.le hu hb.ne')
  have hp : (256 : ℝ) ≤ precision N := by exact_mod_cast (large N hN).1
  have he : (1-rad N^b)⁻¹ ≤ 5*(2:ℝ)^precision N := by
    refine (radiusGap hN hb hb').trans ?_
    have h : 1 ≤ (precision N : ℝ)*b :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by exact_mod_cast hb)
    exact (div_le_self (by positivity) h).trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast precisionBound N) (by norm_num))
  have h := log_le_log (inv_pos.mpr ht) he
  rw [log_inv,log_mul (by norm_num) (by positivity),log_pow] at h
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 5 by norm_num),
    mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) (precision N))]

theorem rootCycle {N b : ℕ} (hN : 2 ≤ N) (hb : 0 < b) :
    let w := root (grid N) ^ b
    w ^ grid N = 1 ∧ ‖w‖ = 1 ∧
    0 < rad N ^ b ∧ rad N ^ b < 1 ∧ (rad N ^ b)^orderOf w ≤ 1/2 := by
  have hm := (gridBounds N hN).1
  have hm0 : 0 < grid N := by omega
  have hr : IsPrimitiveRoot (root (grid N)) (grid N) := Complex.isPrimitiveRoot_exp _ hm0.ne'
  let u := root (grid N)^b
  have h : u ^ grid N = 1 := by
    unfold u
    rw [← pow_mul,Nat.mul_comm,pow_mul,hr.pow_eq_one,one_pow]
  have hu : 0 < orderOf u := (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,hm0,h⟩).orderOf_pos
  have hd : grid N ∣ b*orderOf u := hr.dvd_of_pow_eq_one _ (by rw [pow_mul]; exact pow_orderOf_eq_one u)
  have he := Nat.le_of_dvd (Nat.mul_pos hb hu) hd
  obtain ⟨hp,hq⟩ : 0 < rad N ∧ rad N < 1 := radiusUnit _ _ hm0
  refine ⟨h,by rw [norm_pow,hr.norm'_eq_one hm0.ne',one_pow],pow_pos hp _,
    pow_lt_one₀ hp.le hq hb.ne',?_⟩
  rw [← pow_mul]
  exact (pow_le_pow_of_le_one hp.le hq.le he).trans (smallRadius N _ _ hN hm0 (precisionBound N))

theorem poleEq (N b s : ℕ) :
    1-point N s^b = distPole (rad N^b) ((root (grid N)^b)^s) := by
  rw [point,mul_pow,← pow_mul,Nat.mul_comm s b,pow_mul,distPole,Complex.ofReal_pow]

/-- Equation (11) with numerical constants for both means. -/
theorem equation11 {N b : ℕ} (hN : 2^256 ≤ N) (hb : 0 < b) (hb' : b ≤ 2*Nat.sqrt N) :
    (∑ s ∈ range (grid N), (‖1-point N s^b‖)⁻¹) / (grid N : ℝ) ≤ 5*precision N ∧
    (∑ s ∈ range (grid N), (‖1-point N s^b‖^2)⁻¹) / (grid N : ℝ) ≤
      15*N/((precision N : ℝ)*b) := by
  obtain ⟨hw,hn,ht,ht1,hl⟩ := rootCycle (by omega : 2 ≤ N) hb
  have hg := (gridBounds N (by omega)).1
  have hm : 0 < grid N := by omega
  have hmr : 0 < (grid N : ℝ) := by positivity
  simp_rw [poleEq]
  constructor
  · rw [div_le_iff₀ hmr,mul_comm (5*_)]
    exact (linearMean hm hw hn ht.le ht1 hl).trans
      (mul_le_mul_of_nonneg_left (logGap hN hb hb') hmr.le)
  · rw [div_le_iff₀ hmr,mul_comm (15*_/ _)]
    refine (squareMean hm hw hn ht.le ht1 hl).trans (mul_le_mul_of_nonneg_left ?_ hmr.le)
    exact (show 3/(1-rad N^b) = 3*(1-rad N^b)⁻¹ by ring).trans_le
      ((mul_le_mul_of_nonneg_left (radiusGap hN hb hb') (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring))

#print axioms equation11
end Rectangles.Analysis
