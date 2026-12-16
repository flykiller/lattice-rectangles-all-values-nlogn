import SharedMesh
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Finset
open scoped Classical
variable {N A B : ℕ} {p q r : VecZ}

def firstZ (A : ℕ) (i : VecZ) : ℂ := (((i.1:ℝ)/A:ℝ):ℂ)
def secondZ (B : ℕ) (i : VecZ) : ℂ := (((i.2:ℝ)/B:ℝ):ℂ)
def oneZ (_ : VecZ) : ℂ := 1
def boxForm (A B : ℕ) (a b : ℂ) := formZ oneZ (secondZ B) (firstZ A) a b
def boxFrame (N A B : ℕ) (a b : ℂ) := roundFrame N oneZ (secondZ B) (firstZ A) a b
def skipped (s : SliceZ) (F : FrameZ) := (areaZ s).filter (fun i => ¬ F.keep i)
def deltaZ (p q r : VecZ) : ℤ :=
  (q.1-p.1)*(r.2-p.2)-(r.1-p.1)*(q.2-p.2)

theorem formReal (A B : ℕ) (a b : ℂ) (i : VecZ) :
    (boxForm A B a b i).re = a.re + b.re*((i.2:ℝ)/B) + (i.1:ℝ)/A := by
  simp [boxForm,formZ,oneZ,twoZ,secondZ,firstZ]

theorem determinantKey (ha : 0 < A) (B : ℕ) (a b : ℂ) (p q r : VecZ) :
    let f := fun i => (boxForm A B a b i).re
    (deltaZ p q r:ℝ) = A*((f q - f p)*((r.2:ℝ)-p.2)-(f r-f p)*((q.2:ℝ)-p.2)) := by
  simp only [formReal,deltaZ]
  push_cast
  field_simp
  ring

theorem collinearKey (ha : 0 < A) (hs : (A:ℝ)*B ≤ 192*growthR N^2)
    (a b : ℂ) (p q r : VecZ)
    (h : ∀ i ∈ ({p,q,r}:Finset VecZ),
      i ∈ gridBox A B ∧ |(boxForm A B a b i).re| ≤ reserveZ N) :
    deltaZ p q r = 0 := by
  let f := fun i => (boxForm A B a b i).re
  obtain ⟨hp,he⟩ := h p (by simp)
  obtain ⟨hq,hj⟩ := h q (by simp)
  obtain ⟨hr,hk⟩ := h r (by simp)
  have hy : |(q.2:ℝ)-r.2| + |(r.2:ℝ)-p.2| + |(p.2:ℝ)-q.2| ≤ 2*B := by
    simp only [gridBox,mem_product,mem_Icc] at hp hq hr
    exact_mod_cast (show |q.2-r.2| + |r.2-p.2| + |p.2-q.2| ≤ 2*(B:ℤ) by
      simp only [abs_eq_max_neg]; omega)
  have hg : 0 < growthR N := by unfold growthR; positivity
  have hd : |(deltaZ p q r:ℝ)| < 1 := by
    have hu := (reservePos N).le
    rw [determinantKey ha B a b,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    change (A:ℝ) * |(f q-f p)*((r.2:ℝ)-p.2)-(f r-f p)*((q.2:ℝ)-p.2)| < 1
    rw [show (f q-f p)*((r.2:ℝ)-p.2)-(f r-f p)*((q.2:ℝ)-p.2) =
      f p*((q.2:ℝ)-r.2)+f q*((r.2:ℝ)-p.2)+f r*((p.2:ℝ)-q.2) by ring]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      ((abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)) (Nat.cast_nonneg _))
    rw [abs_mul,abs_mul,abs_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right he (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hj (abs_nonneg _)))
      (mul_le_mul_of_nonneg_right hk (abs_nonneg _))) (Nat.cast_nonneg _)) ?_
    rw [← mul_add,← mul_add]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hy hu) (Nat.cast_nonneg _)) ?_
    rw [show (A:ℝ)*(reserveZ N*(2*B)) = 2*A*B/(512*growthR N^2)
      by unfold reserveZ; ring,div_lt_iff₀ (by positivity)]
    nlinarith
  have hh : |deltaZ p q r| < 1 := by exact_mod_cast hd
  have := abs_lt.mp hh
  omega

theorem reservedLine (s : SliceZ) (ha : 0 < s.A)
    (hs : (s.A:ℝ)*s.B ≤ 192*growthR N^2) (a b : ℂ)
    (hp : p ∈ skipped s (boxFrame N s.A s.B a b))
    (hq : q ∈ skipped s (boxFrame N s.A s.B a b))
    (hr : r ∈ skipped s (boxFrame N s.A s.B a b)) : deltaZ p q r = 0 := by
  apply collinearKey ha hs (unpackZ N (digitZ N a)) (unpackZ N (digitZ N b))
  intro i hi
  have hh : i ∈ skipped s (boxFrame N s.A s.B a b) := by
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> assumption
  obtain ⟨hg,hn⟩ := mem_filter.mp hh
  exact ⟨(mem_filter.mp hg).1,le_of_not_gt hn⟩

theorem secondSmall (hi : p ∈ gridBox A B) : ‖secondZ B p‖ ≤ 1 := by
  have hm := mem_Icc.mp (mem_product.mp hi).2
  rw [secondZ,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (div_nonneg (Int.cast_nonneg hm.1) (Nat.cast_nonneg _))]
  by_cases hb : B = 0
  · simp [hb]
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast hm.2)

end Rectangles.Analysis.Line
