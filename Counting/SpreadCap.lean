import SafeGrid
import EndToEnd
noncomputable section
namespace Rectangles.Analysis.Spread
open Finset Safe
set_option maxHeartbeats 600000
variable {N t : ℕ} {x : ℝ} {k : ℤ}

-- Bound every partial product, even when a numerator vanishes.
private def label (k j : ℤ) := (decide (k < j), (k-j).natAbs-1)

private theorem distinct (k : ℤ) (S : Finset ℤ) :
    ∀ a ∈ S.erase k, ∀ b ∈ S.erase k, label k a = label k b → a = b := by
  intro a ha b hb e
  have := (mem_erase.mp ha).1
  have := (mem_erase.mp hb).1
  simp only [label,Prod.mk.injEq,decide_eq_decide] at e
  omega

theorem factorialProduct (m : ℕ) :
    (∏ j ∈ range m, (m:ℝ)/(↑(j+1:ℕ):ℝ)) ≤ 2^(2*m) := by
  rw [prod_div_distrib,prod_const,card_range,← Nat.cast_prod,prod_range_add_one_eq_factorial]
  refine (Real.pow_div_factorial_le_exp _ (by positivity) _).trans ?_
  rw [show (m:ℝ) = (m:ℝ)*1 by ring,Real.exp_nat_mul,pow_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _

theorem partialWeight (hk : k ∈ nodes t) (ha : 0 ≤ x) (hb : x ≤ 1) (S : Finset ℤ)
    (hs : S ⊆ nodes t) : |weight S atNode x k| ≤ 2^(8*t) := by
  let m := 2*t
  let A := (S.erase k).image (label k)
  let T := (univ : Finset Bool) ×ˢ range m
  let f (z : Bool × ℕ) := (m:ℝ)/(↑(z.2+1:ℕ):ℝ)
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  have sub : A ⊆ T := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    obtain ⟨u,v⟩ := mem_Icc.mp (hs (mem_erase.mp hj).2)
    simp only [T,label,mem_product,mem_univ,true_and,mem_range,m]
    omega
  have large : 1 ≤ ∏ z ∈ T \ A, f z := by
    rw [← Finset.prod_const_one (s := T \ A)]
    apply prod_le_prod₀ (fun _ _ => zero_le_one)
    intro z hz
    have := mem_range.mp (mem_product.mp (mem_sdiff.mp hz).1).2
    exact (one_le_div (by positivity : 0 < (↑(z.2+1:ℕ):ℝ))).mpr (by exact_mod_cast this)
  have nonneg : 0 ≤ ∏ z ∈ A, f z := prod_nonneg (fun _ _ => by unfold f; positivity)
  have total : ∏ z ∈ A, f z ≤ ∏ z ∈ T, f z := by
    exact (le_mul_of_one_le_left nonneg large).trans_eq (prod_sdiff sub)
  rw [show A=(S.erase k).image (label k) from rfl,prod_image (distinct k S),
    prod_product,Fintype.prod_bool] at total
  refine le_trans ?_ (total.trans ?_)
  · rw [weight,Lagrange.basis,Polynomial.eval_prod,abs_prod]
    refine prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
    intro j hj
    obtain ⟨ne,hmem⟩ := mem_erase.mp hj
    obtain ⟨a,b⟩ := mem_Icc.mp (hs hmem)
    have hpos : 0 < (k-j).natAbs := by omega
    have den : (↑((k-j).natAbs-1+1):ℝ) = |(k:ℝ)-j| := by
      rw [Nat.sub_add_cancel hpos,← Int.cast_sub,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    simp only [Lagrange.basisDivisor,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_sub,Polynomial.eval_X,atNode,f,label,den,← div_eq_inv_mul]
    rw [abs_div]
    gcongr
    have h1 : (1:ℝ)-t ≤ j := by exact_mod_cast a
    have h2 : (j:ℝ) ≤ t := by exact_mod_cast b
    unfold m; push_cast
    rw [abs_le]
    constructor <;> linarith
  · have h := factorialProduct m
    exact (mul_le_mul h h (by positivity) (by positivity)).trans_eq (by
      rw [← pow_add]; unfold m; congr 1; omega)

theorem lagCap (N : ℕ) (s : Source) (hk : k ∈ nodes (wideWidth N)) :
    |wideLag N s k| ≤ 2^(8*wideWidth N) :=
  partialWeight hk (Int.fract_nonneg _) (Int.fract_lt_one _).le _ (fun _ h => h)


theorem massCap (hn : 2 ≤ N) (w : Bool) : mass N w ≤ 2^(3*precision N+12) := by
  have hp : (N:ℝ) ≤ 2^precision N := by exact_mod_cast precisionBound N
  have h : mass N w ≤ mass N false + N * mass N true := by
    have a (v) : 0 ≤ mass N v := sum_nonneg (fun _ _ => norm_nonneg _)
    cases w
    · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (a _))
    · exact (le_mul_of_one_le_left (a _) (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)).trans
        (le_add_of_nonneg_left (a _))
  refine h.trans ((twoMasses hn).trans ?_)
  rw [pow_add,mul_comm 3 (precision N),pow_mul]
  calc
    _ ≤ 4000*(N:ℝ)^2*N := mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)
    _ = (N:ℝ)^3 * 4000 := by ring
    _ ≤ _ := by gcongr; norm_num

def inputExp (N : ℕ) := 12*precision N+178

theorem uniformCap (hn : 2 ≤ N) (w : Bool) (j : ℕ) :
    ‖wideUniformArray N w j‖ ≤ (2:ℝ)^inputExp N := by
  have ht := (widthBounds hn).2
  have h1 : (2*(wideWidth N:ℝ)) ≤ 2^(precision N+6) := by
    have h : precision N < 2^precision N := Nat.lt_two_pow_self
    have hg : 0 < 2^precision N := by positivity
    unfold wideWidth
    exact_mod_cast (show 2*(width N+20) ≤ 2^(precision N+6) by rw [pow_add]; omega)
  let a := (2:ℝ)^(8*wideWidth N)
  have he (s : Source) (hs : s ∈ sources N) :
      ‖shifted N w s‖ = ‖coefficient N w s‖ := by
    have hd := (mem_Ico.mp (mem_sigma.mp hs).1).1
    rw [shifted,norm_mul,Poles.wave,norm_pow,norm_inv,
      (Poles.primitivePhaseOrder hd s.2).norm'_eq_one (by omega),inv_one,one_pow,mul_one]
  rw [wideUniformArray]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ s ∈ sources N, ‖coefficient N w s‖ * (2*(wideWidth N:ℝ)*a) := by
      apply sum_le_sum
      intro s hs
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _k ∈ nodes (wideWidth N), ‖coefficient N w s‖*a := by
          apply sum_le_sum
          intro k hk
          split
          · rw [norm_mul,he s hs,Complex.norm_real,Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (lagCap N s hk) (norm_nonneg _)
          · rw [norm_zero]; unfold a; positivity
        _ = _ := by rw [sum_const,nodeCount,nsmul_eq_mul]; push_cast; ring
    _ = mass N w * (2*(wideWidth N:ℝ)*a) := by rw [← sum_mul]; rfl
    _ ≤ 2^(3*precision N+12) * (2^(precision N+6)*a) := by
      unfold a; gcongr; exact massCap hn w
    _ ≤ _ := by
      unfold a inputExp wideWidth
      rw [← pow_add,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

end Rectangles.Analysis.Spread
