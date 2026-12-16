import SharedKernel
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Finset
open scoped Classical
variable {N : ℕ}

def fineZ (N : ℕ) : ℕ := 2^(precision N/60)
def reserveZ (N : ℕ) := 1/(512*growthR N^2)
def stepZ (N : ℕ) := reserveZ N/(8*fineZ N)
def digitZ (N : ℕ) (z : ℂ) : VecZ := (round (z.re/stepZ N),round (z.im/stepZ N))
def unpackZ (N : ℕ) (k : VecZ) : ℂ := ⟨k.1*stepZ N,k.2*stepZ N⟩
def diffZ (N : ℕ) (z : ℂ) := z-unpackZ N (digitZ N z)
def formZ (u v j : FieldZ) (a b : ℂ) (i : VecZ) := twoZ u v a b i + j i
def makeFrame (N : ℕ) (u v j : FieldZ) (key : VecZ × VecZ) : FrameZ :=
  let w := formZ u v j (unpackZ N key.1) (unpackZ N key.2)
  ⟨u,v,w,fun i => reserveZ N < |(w i).re|⟩
def roundFrame (N : ℕ) (u v j : FieldZ) (a b : ℂ) :=
  makeFrame N u v j (digitZ N a,digitZ N b)

theorem fineBounds (N : ℕ) : 1 ≤ fineZ N ∧ growthR N ≤ 64*(fineZ N:ℝ)^6 := by
  constructor
  · exact Nat.one_le_pow _ _ (by decide)
  · rw [fineZ,growthR,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,show (64 : ℝ) = 2^6 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem reservePos (N : ℕ) : 0 < reserveZ N := by unfold reserveZ growthR; positivity
theorem stepPos (N : ℕ) : 0 < stepZ N := by unfold stepZ reserveZ growthR fineZ; positivity
theorem diffBound (N : ℕ) (z : ℂ) : ‖diffZ N z‖ ≤ stepZ N := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [diffZ,Complex.sub_re,Complex.sub_im,unpackZ,digitZ]
  have h1 := snapBound (stepPos N) z.re
  have h2 := snapBound (stepPos N) z.im
  rw [abs_sub_comm] at h1 h2
  unfold snap at *
  linarith

theorem actualEq (N : ℕ) (u v j : FieldZ) (a b h : ℂ) (i : VecZ) :
    actualZ (roundFrame N u v j a b) (diffZ N a) (diffZ N b) h i =
    h * formZ u v j a b i := by
  simp only [actualZ,roundFrame,makeFrame,formZ,diffZ,twoZ]
  ring

theorem ratioBound (N : ℕ) (u v j : FieldZ) (a b : ℂ) (i : VecZ)
    (hu : ‖u i‖ ≤ 1) (hv : ‖v i‖ ≤ 1) (hk : (roundFrame N u v j a b).keep i) :
    let F := roundFrame N u v j a b
    F.w i ≠ 0 ∧ ‖ratioZ F (diffZ N a) (diffZ N b) i‖^6 ≤ 1/(64*growthR N) := by
  let F := roundFrame N u v j a b
  have he : reserveZ N < ‖F.w i‖ :=
    lt_of_lt_of_le (show reserveZ N < |(F.w i).re| from hk) (Complex.abs_re_le_norm _)
  have hp := (reservePos N).trans he
  have hg : 0 < growthR N := by unfold growthR; positivity
  have hd : 0 < (fineZ N:ℝ) := by unfold fineZ; positivity
  have hs : ‖twoZ u v (diffZ N a) (diffZ N b) i‖ ≤ 2*stepZ N := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    linarith only [(mul_le_of_le_one_right (norm_nonneg _) hu).trans (diffBound N a),
      (mul_le_of_le_one_right (norm_nonneg _) hv).trans (diffBound N b)]
  refine ⟨norm_pos_iff.mp hp,?_⟩
  have ht : ‖ratioZ F (diffZ N a) (diffZ N b) i‖ ≤ 1/(4*(fineZ N:ℝ)) := by
    rw [ratioZ,norm_div,div_le_div_iff₀ hp (by positivity)]
    change ‖twoZ u v _ _ i‖ * _ ≤ _
    have hh : 2*stepZ N*(4*(fineZ N:ℝ)) = reserveZ N := by rw [stepZ]; field_simp; ring
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans (hh.le.trans he.le)
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 6).trans ?_
  rw [div_pow,one_pow,mul_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [(fineBounds N).2]

theorem meshBudget (hN : 2 ≤ N) (sample : ℕ) (s : SliceZ) (u v j : FieldZ)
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
  simpa only [F,actualEq] using sharedBudget hN sample s F G c w _ _ _ hw ha
end Rectangles.Analysis.Line
