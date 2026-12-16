import SharedSize
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Finset
open scoped Classical
variable {N : ℕ} {s : SliceZ} {a b : ℂ} {p q r : VecZ}

def reflectZ (p q r : VecZ) : VecZ := (p.1+r.1-q.1,p.2+r.2-q.2)

theorem chord (hd : deltaZ p q r = 0) (u v j k : ℤ) :
    (projZ u v r - projZ u v p)*(projZ j k q - projZ j k p) =
    (projZ u v q - projZ u v p)*(projZ j k r - projZ j k p) := by
  unfold projZ
  unfold deltaZ at hd
  linear_combination (v*j-u*k)*hd

theorem convexChord {x y z l h : ℝ} {d e : ℤ}
    (h1 : l ≤ x ∧ x ≤ h) (h2 : l ≤ z ∧ z ≤ h)
    (hd : 0 < d) (he : 0 ≤ e) (hf : e ≤ d)
    (hh : (d:ℝ)*(y-x) = (e:ℝ)*(z-x)) : l ≤ x+z-y ∧ x+z-y ≤ h := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hu : (0:ℝ) ≤ e := by exact_mod_cast he
  have hv : 0 ≤ (d:ℝ)-e := sub_nonneg.mpr (by exact_mod_cast hf)
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hh,mul_le_mul_of_nonneg_left h1.1 hu,mul_le_mul_of_nonneg_left h2.1 hv]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hh,mul_le_mul_of_nonneg_left h1.2 hu,mul_le_mul_of_nonneg_left h2.2 hv]

theorem reflectInside (ha : 0 < s.A) (hs : (s.A:ℝ)*s.B ≤ 192*growthR N^2)
    (hp : p ∈ skipped s (boxFrame N s.A s.B a b))
    (hq : q ∈ skipped s (boxFrame N s.A s.B a b))
    (hr : r ∈ skipped s (boxFrame N s.A s.B a b))
    (hpq : projZ s.a s.b p < projZ s.a s.b q)
    (hqr : projZ s.a s.b q ≤ projZ s.a s.b r) :
    reflectZ p q r ∈ skipped s (boxFrame N s.A s.B a b) := by
  have hd := reservedLine s ha hs a b hp hq hr
  let d := projZ s.a s.b r - projZ s.a s.b p
  let e := projZ s.a s.b q - projZ s.a s.b p
  have h1 : 0 < d := by unfold d; omega
  have h2 : 0 ≤ e := by unfold e; omega
  have h3 : e ≤ d := by unfold d e; omega
  have hx : (d:ℝ)*((q.1:ℝ)-p.1) = (e:ℝ)*((r.1:ℝ)-p.1) := by
    exact_mod_cast (show d*(q.1-p.1) = e*(r.1-p.1) by
      simpa only [d,e,projZ,one_mul,zero_mul,add_zero] using chord hd s.a s.b 1 0)
  have hy : (d:ℝ)*((q.2:ℝ)-p.2) = (e:ℝ)*((r.2:ℝ)-p.2) := by
    exact_mod_cast (show d*(q.2-p.2) = e*(r.2-p.2) by
      simpa only [d,e,projZ,one_mul,zero_mul,zero_add] using chord hd s.a s.b 0 1)
  have he : projZ s.a s.b (reflectZ p q r) = projZ s.a s.b p + projZ s.a s.b r - projZ s.a s.b q := by
    simp only [projZ,reflectZ]; ring
  let f := fun i => (boxForm s.A s.B (unpackZ N (digitZ N a)) (unpackZ N (digitZ N b)) i).re
  have hch : (d:ℝ)*(f q-f p) = (e:ℝ)*(f r-f p) := by
    simp only [f,formReal]
    linear_combination (s.A:ℝ)⁻¹*hx + (unpackZ N (digitZ N b)).re*(s.B:ℝ)⁻¹*hy
  have hf : f (reflectZ p q r) = f p+f r-f q := by
    simp only [f,formReal,reflectZ,Int.cast_add,Int.cast_sub]
    ring
  obtain ⟨hp',hp''⟩ := mem_filter.mp hp
  obtain ⟨hr',hr''⟩ := mem_filter.mp hr
  refine mem_filter.mpr ⟨?_,?_⟩
  · simp only [areaZ,regionZ,gridBox,mem_filter,mem_product,mem_Icc] at hp' hr' ⊢
    rw [he]
    refine ⟨⟨?_,?_⟩,by omega⟩
    · have h := convexChord (by exact_mod_cast hp'.1.1 : (0:ℝ) ≤ p.1 ∧ (p.1:ℝ) ≤ s.A)
        (by exact_mod_cast hr'.1.1) h1 h2 h3 hx
      exact_mod_cast h
    · have h := convexChord (by exact_mod_cast hp'.1.2 : (0:ℝ) ≤ p.2 ∧ (p.2:ℝ) ≤ s.B)
        (by exact_mod_cast hr'.1.2) h1 h2 h3 hy
      exact_mod_cast h
  · change ¬ reserveZ N < |f (reflectZ p q r)|
    rw [hf,not_lt,abs_le]
    exact convexChord (abs_le.mp (le_of_not_gt hp'')) (abs_le.mp (le_of_not_gt hr'')) h1 h2 h3 hch
end Rectangles.Analysis.Line
