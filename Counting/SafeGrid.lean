import SafeRadius
noncomputable section
namespace Rectangles.Analysis.Safe
open Real Finset Poles Spread
open scoped Classical
variable {N n d : ℕ}

def wideWidth (N : ℕ) := width N + 20
def wideApproxPhase (N n : ℕ) (u : U d) :=
  let a := angleAt (size N) (offset N n)
  wave (primitivePhase u) (middle N) * (osc a (baseIndex N u) * stencil (wideWidth N) a (frac N u))

def widePhaseBound (N : ℕ) : ℝ := 2*wideWidth N*(π*fill N/8)^(2*wideWidth N)

theorem wideApproxPhaseError {N n : ℕ} (hN : 2 ≤ N) (hn : 0 < n) (hu : n ≤ N)
    (hd : 0 < d) (u : U d) :
    ‖wave (primitivePhase u) n - wideApproxPhase N n u‖ ≤ widePhaseBound N := by
  have he : ‖wave (primitivePhase u) (middle N)‖ = 1 := by
    rw [wave,norm_pow,norm_inv,(primitivePhaseOrder hd u).norm'_eq_one hd.ne',inv_one,one_pow]
  rw [shiftPhase N n hd u,wideApproxPhase,← mul_sub,← mul_sub,norm_mul,he,one_mul,norm_mul,
    normOsc,one_mul]
  have hw : 0 < wideWidth N := by unfold wideWidth; have := (widthBounds hN).1; omega
  refine (stencilError hw (Int.fract_nonneg _) (Int.fract_lt_one _).le _).trans ?_
  unfold widePhaseBound
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith only [angleBound hn hu]) _) (by positivity)

def wideLag (N : ℕ) (s : Source) (k : ℤ) := weight (nodes (wideWidth N)) atNode (frac N s.2) k
def wideUniformArray (N : ℕ) (ord : Bool) (j : ℕ) :=
  ∑ s ∈ sources N, ∑ k ∈ nodes (wideWidth N),
    if indexAt N s.2 k = j then shifted N ord s * (wideLag N s k:ℂ) else 0

def wideSampled (N : ℕ) (ord : Bool) (n : ℕ) :=
  dft (size N) (wideUniformArray N ord) (wrap (size N) (offset N n))

theorem wideOneSource (N : ℕ) (ord : Bool) (n : ℕ) (s : Source) :
    (∑ k ∈ nodes (wideWidth N), ∑ j ∈ range (size N),
      (if indexAt N s.2 k = j then shifted N ord s * (wideLag N s k:ℂ) else 0) *
        osc (angleAt (size N) (wrap (size N) (offset N n))) j) =
    coefficient N ord s * wideApproxPhase N n s.2 := by
  simp only [wideApproxPhase,stencil,interpolant,mul_sum]
  apply sum_congr rfl
  intro k _
  have hm := wrapMem (sizePos N) (baseIndex N s.2+k)
  rw [sum_eq_single_of_mem _ hm]
  · simp only [indexAt, ite_true, bothWrap (sizePos N), Int.cast_add, oscAdd, shifted, wideLag, atNode]
    ring
  · intro j _ hj
    rw [indexAt, ite_eq_right (Ne.symm hj), zero_mul]

theorem wideScatterIdentity (N : ℕ) (ord : Bool) (n : ℕ) :
    wideSampled N ord n = ∑ s ∈ sources N, coefficient N ord s * wideApproxPhase N n s.2 := by
  simp only [wideSampled,dft,wideUniformArray,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  exact wideOneSource N ord n s

theorem wideOrderError {N n : ℕ} (hN : 2 ≤ N) (hn : 0 < n) (hu : n ≤ N) (ord : Bool) :
    ‖wideSampled N ord n - jointOrder ord (Nat.sqrt N) (weights N) n‖ ≤
      Spread.mass N ord * widePhaseBound N := by
  have he : jointOrder ord (Nat.sqrt N) (weights N) n =
      ∑ s ∈ sources N, coefficient N ord s * wave (primitivePhase s.2) n := by
    rw [sources,sum_sigma,jointOrder]
    simp only [coefficient,mul_comm]
  rw [wideScatterIdentity,he,← sum_sub_distrib,Spread.mass,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro s hs
  rw [← mul_sub,norm_mul,norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (wideApproxPhaseError hN hn hu
    (mem_Ico.mp (mem_sigma.mp hs).1).1 _) (norm_nonneg _)

def wideSpreadMain (N n : ℕ) :=
  if n = 0 then 0 else
    wideSampled N false n + n*wideSampled N true n + third (Nat.sqrt N) (weights N) true n * Complex.I

def wideSpreadError (N : ℕ) := (Spread.mass N false + N * Spread.mass N true) * widePhaseBound N

theorem wideSpreadBound {N n : ℕ} (hN : 2 ≤ N) (hn : 0 < n) (hu : n ≤ N) :
    ‖wideSpreadMain N n - jointMain N n‖ ≤ wideSpreadError N := by
  simp only [wideSpreadMain,jointMain,ite_eq_right hn.ne',add_sub_add_right_eq_sub,
    add_sub_add_comm,← mul_sub]
  rw [wideSpreadError,add_mul,mul_assoc]
  apply norm_add_le_of_le (wideOrderError hN hn hu false)
  rw [norm_mul,Complex.norm_natCast]
  exact mul_le_mul (Nat.cast_le.mpr hu) (wideOrderError hN hn hu true) (norm_nonneg _)
    (Nat.cast_nonneg _)

theorem widthLoss (hN : 2 ≤ N) :
    widePhaseBound N ≤ 21*(2/5:ℝ)^40 * phaseBound N := by
  have hw : (1:ℝ) ≤ width N := by exact_mod_cast (widthBounds hN).1
  have hf := (fillBounds hN).2
  have hp : 0 ≤ π*fill N/8 := by unfold fill; positivity
  have hu : π*fill N/8 ≤ 2/5 := by
    linarith only [mul_le_mul_of_nonneg_left hf pi_pos.le,pi_lt_d4]
  unfold widePhaseBound wideWidth phaseBound
  rw [Nat.mul_add,pow_add,Nat.cast_add]
  push_cast
  calc
    _ ≤ 2*(21*(width N:ℝ))*((π*fill N/8)^(2*width N)*(2/5)^40) := by
      gcongr ; linarith
    _ = _ := by ring

theorem wideMargin (hN : 2 ≤ N) : wideSpreadError N ≤ 1/32 := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl := log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  have hq : 0 ≤ widePhaseBound N := by unfold widePhaseBound fill; positivity
  have hr := (widthLoss hN).trans (mul_le_mul_of_nonneg_left (phaseRate hN) (by positivity))
  refine (mul_le_mul (twoMasses hN) hr hq (by positivity)).trans ?_
  have he : (N:ℝ)^2 * exp (-(2011/1000)*log N) = exp (-(11/1000)*log N) := by
    conv => lhs; lhs; lhs; rw [← exp_log hp]
    rw [← exp_nat_mul,← exp_add]
    congr 1
    push_cast
    ring
  have hh : log N ^ 2 ≤ 1000^2 * exp (11/1000*log N) := by
    have hu : log N/1000 ≤ exp (log N/1000) := by linarith only [add_one_le_exp (log N/1000)]
    calc
      _ = 1000^2*(log N/1000)^2 := by ring
      _ ≤ 1000^2*exp (log N/1000)^2 := by gcongr
      _ ≤ _ := by
        rw [← exp_nat_mul]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [exp_le_exp]; norm_num; linarith
  calc
    _ = 40000*21*(2/5:ℝ)^40 * log N^2 * exp (-(11/1000)*log N) := by rw [← he]; ring
    _ ≤ 40000*21*(2/5:ℝ)^40 * (1000^2*exp (11/1000*log N)) *
        exp (-(11/1000)*log N) := by gcongr
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc (1000^2:ℝ),← exp_add,neg_mul,add_neg_cancel,exp_zero]
      norm_num

end Rectangles.Analysis.Safe
