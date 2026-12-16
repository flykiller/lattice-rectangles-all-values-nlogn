import SharedError
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Finset Polynomial
open scoped Classical
variable {N : ℕ}

structure FrameZ where
  u : FieldZ
  v : FieldZ
  w : FieldZ
  keep : VecZ → Prop

def guarded (F : FrameZ) (g : FieldZ) (i : VecZ) : ℂ := if F.keep i then g i else 0
def ratioZ (F : FrameZ) (x y : ℂ) (i : VecZ) := twoZ F.u F.v x y i / F.w i
def actualZ (F : FrameZ) (x y h : ℂ) (i : VecZ) := h*(twoZ F.u F.v x y i + F.w i)
def retained (s : SliceZ) (F : FrameZ) := (areaZ s).filter F.keep

def singularRead (s : SliceZ) (F : FrameZ) (g : FieldZ) (x y h : ℂ) (d : ℕ) :=
  (h^d)⁻¹ * twoRead s (fun i => guarded F g i * ((F.w i)^d)⁻¹)
    (fun i => F.u i / F.w i) (fun i => F.v i / F.w i) x y (inversePoly d) 564

theorem singularEq (s : SliceZ) (F : FrameZ) (g : FieldZ) (x y h : ℂ)
    {d : ℕ} (hd : d ≤ 2) :
    singularRead s F g x y h d =
    ∑ i ∈ areaZ s, guarded F g i * invZ d (h*F.w i) (ratioZ F x y i) := by
  rw [singularRead,twoReadEq _ _ _ _ _ _ (inverseDegree hd),mul_sum]
  apply sum_congr rfl
  intro i _
  have he : twoZ (fun j => F.u j / F.w j) (fun j => F.v j / F.w j) x y i =
      ratioZ F x y i := by unfold ratioZ twoZ; ring
  rw [he,invZ,mul_pow,mul_inv]
  ring

def sharedRead (s : SliceZ) (F : FrameZ) (g : FieldZ) (w : Bool) (R : ℝ) (x y h : ℂ) :=
  smooth w 0 * singularRead s F g x y h 2 +
  deriv (smooth w) 0 * singularRead s F g x y h 1 +
  threeRead s (guarded F g) F.u F.v F.w x y h (regular w R) 94

def approxAt (F : FrameZ) (w : Bool) (R : ℝ) (x y h : ℂ) (i : VecZ) :=
  approxZ w R (h*F.w i) (ratioZ F x y i) (actualZ F x y h i)

theorem sharedEq (s : SliceZ) (F : FrameZ) (g : FieldZ) (w : Bool)
    {R : ℝ} (hr : 1 ≤ R) (x y h : ℂ) :
    sharedRead s F g w R x y h =
    ∑ i ∈ retained s F, g i * approxAt F w R x y h i := by
  rw [sharedRead,singularEq _ _ _ _ _ _ (by decide : 2 ≤ 2),singularEq _ _ _ _ _ _ (by decide : 1 ≤ 2),
    threeReadEq _ _ _ _ _ _ _ _ (degreeRegular w hr),mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,
    retained,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : F.keep i
  · simp only [guarded,hi,ite_true,approxAt,approxZ,actualZ]
    ring
  · simp [guarded,hi]

-- The weight basis is shared. Only its three multipliers vary with the group.
def linearRead (s : SliceZ) (F : FrameZ) (G : Fin 3 → FieldZ) (c : Fin 3 → ℂ)
    (w : Bool) (R : ℝ) (x y h : ℂ) :=
  ∑ j, c j * sharedRead s F (G j) w R x y h
def linearWt (G : Fin 3 → FieldZ) (c : Fin 3 → ℂ) (i : VecZ) := ∑ j, c j * G j i

theorem linearEq (s : SliceZ) (F : FrameZ) (G : Fin 3 → FieldZ) (c : Fin 3 → ℂ)
    (w : Bool) {R : ℝ} (hr : 1 ≤ R) (x y h : ℂ) :
    linearRead s F G c w R x y h =
    ∑ i ∈ retained s F, linearWt G c i * approxAt F w R x y h i := by
  simp only [linearRead,sharedEq _ _ _ _ hr,mul_sum,linearWt,sum_mul,mul_assoc]
  exact sum_comm

def admissible (N : ℕ) (s : SliceZ) (F : FrameZ) (x y h : ℂ) :=
  ∀ i ∈ retained s F, F.w i ≠ 0 ∧ ‖ratioZ F x y i‖^6 ≤ 1/(64*growthR N) ∧
    1/(N:ℝ) ≤ ‖actualZ F x y h i‖ ∧ ‖actualZ F x y h i‖ ≤ 1/(16*growthR N)

theorem sharedBudget (hN : 2 ≤ N) (sample : ℕ) (s : SliceZ) (F : FrameZ)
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
    ((approxBound w hr hz he hp (by exact_mod_cast (show 1 ≤ N by omega)) hu).trans (approxBudget hN sample))
end Rectangles.Analysis.Line
