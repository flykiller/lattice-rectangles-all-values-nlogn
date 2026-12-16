import RoundPole
noncomputable section
namespace Rectangles.Analysis.Line.Nodal
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
open scoped Classical
open Far Safe Finset Polynomial
variable {N : ℕ} {R : ℝ} {a z x : ℂ}

def singularRead (R : ℝ) (s : SliceZ) (F : FrameZ) (g : FieldZ) (x y h : ℂ) (d : ℕ) :=
  (h^d)⁻¹ * ∑ k ∈ range (6*orders), (inversePoly d).coeff k *
    powTwoRead s (fun i => guarded F g i * factor R (inversePoly d) (6*orders) d k (F.w i))
      F.u F.v x y k

def poleAt (R : ℝ) (d : ℕ) (h u t : ℂ) :=
  roundedEval R (inversePoly d) (6*orders) d h u t

theorem singularEq (R : ℝ) (s : SliceZ) (F : FrameZ) (g : FieldZ) (x y h : ℂ) (d : ℕ) :
    singularRead R s F g x y h d =
    ∑ i ∈ areaZ s, guarded F g i * poleAt R d h (F.w i) (twoZ F.u F.v x y i) := by
  simp only [singularRead,powTwoEq,poleAt,roundedEval,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  ring

def combined (w : Bool) (R : ℝ) (h u t x : ℂ) :=
  smooth w 0 * poleAt R 2 h u t + deriv (smooth w) 0 * poleAt R 1 h u t + (regular w R).eval x

theorem combinedBound {h u t : ℂ} (w : Bool) (hr : 1 ≤ R) (hz : ‖t/u‖^6 ≤ 1/(64*R))
    (he : x = h*u*(t/u+1)) (hx : 1/(N:ℝ) ≤ ‖x‖) (hn : 1 ≤ (N:ℝ))
    (hu : ‖x‖ ≤ 1/(16*R)) :
    ‖combined w R h u t x - kernel w x‖ ≤ 384*(N:ℝ)^2 * truncZ R := by
  obtain ⟨ht,hb⟩ := invBase hr hz he hx hn
  have hp : 0 < R := by linarith
  have hr' : 0 ≤ rate R := by unfold rate; positivity
  have ha (d : ℕ) (hd : d ≤ 2) :
      ‖poleAt R d h u t - invZ d (h*u) (t/u)‖ ≤ rate R * (2*N:ℝ)^d := by
    refine (polyPerturb hr (inverseDegree hd) d h u t ht).trans ?_
    rw [← inv_pow,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb d) hr'
  have ha1 := mul_le_mul (derivBound w) (ha 1 (by decide)) (norm_nonneg _) (by norm_num)
  have ha2 := mul_le_mul (smoothBound w (x:=0) (by norm_num)) (ha 2 (by decide)) (norm_nonneg _) (by norm_num)
  rw [← norm_mul, mul_sub] at ha1 ha2
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (b:=8*(rate R * (2*N:ℝ)^2) + 16*(rate R * (2*N:ℝ)^1)) ?_ (approxBound w hr hz he hx hn hu)).trans ?_)
  · rw [combined,approxZ,add_sub_add_right_eq_sub,add_sub_add_comm]
    exact norm_add_le_of_le ha2 ha1
  · unfold rate at *
    unfold truncZ
    linarith only [mul_le_mul_of_nonneg_right
      (show 8*(2*N:ℝ)^2 + 16*(2*N:ℝ)^1 + 256*(N:ℝ)^2 ≤ 384*(N:ℝ)^2 by nlinarith) hr']

def sharedRead (s : SliceZ) (F : FrameZ) (g : FieldZ) (w : Bool) (R : ℝ) (x y h : ℂ) :=
  smooth w 0 * singularRead R s F g x y h 2 +
  deriv (smooth w) 0 * singularRead R s F g x y h 1 +
  threeRead s (guarded F g) F.u F.v F.w x y h (regular w R) orders

def approxAt (F : FrameZ) (w : Bool) (R : ℝ) (x y h : ℂ) (i : VecZ) :=
  combined w R h (F.w i) (twoZ F.u F.v x y i) (actualZ F x y h i)

theorem sharedEq (s : SliceZ) (F : FrameZ) (g : FieldZ) (w : Bool)
    {R : ℝ} (hr : 1 ≤ R) (x y h : ℂ) :
    sharedRead s F g w R x y h =
    ∑ i ∈ retained s F, g i * approxAt F w R x y h i := by
  rw [sharedRead,singularEq,singularEq,
    threeReadEq _ _ _ _ _ _ _ _ (degreeRegular w hr),mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,
    retained,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : F.keep i
  · simp only [guarded,hi,ite_true,approxAt,combined,actualZ]
    ring
  · simp [guarded,hi]

-- The weight basis is shared. Only its three multipliers vary with the group.
def linearRead (s : SliceZ) (F : FrameZ) (G : Fin 3 → FieldZ) (c : Fin 3 → ℂ)
    (w : Bool) (R : ℝ) (x y h : ℂ) :=
  ∑ j, c j * sharedRead s F (G j) w R x y h
theorem linearEq (s : SliceZ) (F : FrameZ) (G : Fin 3 → FieldZ) (c : Fin 3 → ℂ)
    (w : Bool) {R : ℝ} (hr : 1 ≤ R) (x y h : ℂ) :
    linearRead s F G c w R x y h =
    ∑ i ∈ retained s F, linearWt G c i * approxAt F w R x y h i := by
  simp only [linearRead,sharedEq _ _ _ _ hr,mul_sum,linearWt,sum_mul,mul_assoc]
  exact sum_comm
theorem sharedBudget (hfast : 2^32 ≤ N) (sample : ℝ) (s : SliceZ) (F : FrameZ)
    (G : Fin 3 → FieldZ) (c : Fin 3 → ℂ) (w : Bool) (x y h : ℂ)
    (hw : ∀ i ∈ retained s F, ‖linearWt G c i‖ ≤ 1)
    (ha : admissible N s F x y h) :
    ‖linearRead s F G c w (growthR N) x y h -
      ∑ i ∈ retained s F, linearWt G c i * kernel w (actualZ F x y h i)‖ ≤
      (retained s F).card * (tolerance N sample / N.sqrt) := by
  have hr : 1 ≤ growthR N := one_le_pow₀ (by norm_num)
  rw [linearEq _ _ _ _ _ hr,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => tolerance N sample / N.sqrt) ?_).trans_eq (by simp))
  intro i hi
  obtain ⟨hn,hz,hp,hu⟩ := ha i hi
  have he : actualZ F x y h i = h*F.w i*(ratioZ F x y i+1) := by
    unfold actualZ ratioZ
    field_simp
  rw [← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw i hi)).trans
    ((combinedBound (t:=twoZ F.u F.v x y i) (u:=F.w i) (h:=h) w hr hz he hp (by exact_mod_cast (show 1 ≤ N by omega)) hu).trans (approxBudget hfast sample))
theorem meshBudget (hfast : 2^32 ≤ N) (sample : ℝ) (s : SliceZ) (u v j : FieldZ)
    (G : Fin 3 → FieldZ) (c : Fin 3 → ℂ) (w : Bool) (a b h : ℂ)
    (hb : ∀ i ∈ areaZ s, ‖u i‖ ≤ 1 ∧ ‖v i‖ ≤ 1 ∧ ‖linearWt G c i‖ ≤ 1 ∧
      1/(N:ℝ) ≤ ‖h*formZ u v j a b i‖ ∧ ‖h*formZ u v j a b i‖ ≤ 1/(16*growthR N)) :
    let F := roundFrame N u v j a b
    ‖linearRead s F G c w (growthR N) (diffZ N a) (diffZ N b) h -
      ∑ i ∈ retained s F, linearWt G c i * kernel w (h*formZ u v j a b i)‖ ≤
      (retained s F).card * (tolerance N sample / N.sqrt) := by
  intro F
  have hw (i) (hi : i ∈ retained s F) := (hb i (mem_filter.mp hi).1).2.2.1
  have ha : admissible N s F (diffZ N a) (diffZ N b) h := by
    intro i hi
    obtain ⟨hm,hk⟩ := mem_filter.mp hi
    obtain ⟨hu,hv,_,ht⟩ := hb i hm
    have hr := ratioBound N u v j a b i hu hv hk
    exact ⟨hr.1,hr.2,by unfold F; rw [actualEq]; exact ht⟩
  simpa only [F,actualEq] using sharedBudget hfast sample s F G c w _ _ _ hw ha

end Rectangles.Analysis.Line.Nodal
