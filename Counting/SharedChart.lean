import FastFieldCore
import SharedRow
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset
open scoped Classical
variable {N sample : ℕ}


def abscissa (C : ChartZ) (i : VecZ) := C.o.1 + projZ C.s.a C.s.b i
def liftAt (C : ChartZ) (i : VecZ) := C.o.2 + projZ C.j C.k i
def idx (C : ChartZ) (i : VecZ) := (abscissa C i).toNat
def exponentZ (N sample : ℕ) (u v : ℤ) : ℂ :=
  -((u:ℝ)*depth N:ℝ) + ((angle N sample*u - (v:ℝ))*(2*π):ℝ)*Complex.I
def scaleZ (N sample : ℕ) (C : ChartZ) :=
  exponentZ N sample C.s.a C.j * C.s.A
def offZ (N sample : ℕ) (C : ChartZ) :=
  exponentZ N sample C.o.1 C.o.2 / scaleZ N sample C
def slZ (N sample : ℕ) (C : ChartZ) :=
  exponentZ N sample C.s.b C.k * C.s.B / scaleZ N sample C
def frameChart (N sample : ℕ) (C : ChartZ) :=
  boxFrame N C.s.A C.s.B (offZ N sample C) (slZ N sample C)
def residualIndices (N sample : ℕ) (C : ChartZ) :=
  (skipped C.s (frameChart N sample C)).image (idx C)

structure Fits (N sample : ℕ) (C : ChartZ) : Prop where
  posA : 0 < C.s.A
  posB : 0 < C.s.B
  size : (C.s.A:ℝ)*C.s.B ≤ 192*growthR N^2
  nonzero : scaleZ N sample C ≠ 0
  distinct : Set.InjOn (idx C) ↑(areaZ C.s)
  inside : ∀ i ∈ areaZ C.s, 0 < abscissa C i ∧ idx C i ≤ N.sqrt ∧
    ‖phaseAt N sample (idx C i) (liftAt C i)‖ ≤ 1/(16*growthR N)

variable {C : ChartZ}
theorem chartTag (hc : Fits N sample C) (i : VecZ) (hi : i ∈ areaZ C.s) :
    tag (angle N sample) (idx C i) = liftAt C i := by
  have hh := (hc.inside i hi).2.2
  have he := (Complex.abs_im_le_norm _).trans hh
  have ht : turns N sample (idx C i) = angle N sample * idx C i := by unfold turns angle; ring
  simp only [phaseAt,Complex.add_im,Complex.neg_im,Complex.ofReal_im,neg_zero,zero_add,
    Complex.mul_I_im,Complex.ofReal_re,ht,abs_mul,abs_of_pos (by positivity : 0 < 2*π)] at he
  have hr : 1 ≤ growthR N := one_le_pow₀ (by norm_num)
  have hg : 0 < growthR N := by linarith
  have h1 : 1/(16*growthR N) ≤ 1/16 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have h2 := mul_le_mul_of_nonneg_left (by linarith [pi_gt_d4] : 1 ≤ 2*π)
    (abs_nonneg (angle N sample * idx C i - liftAt C i))
  have hs : |angle N sample*idx C i - liftAt C i| < 1/2 := by linarith
  unfold tag
  rw [round_eq,Int.floor_eq_iff]
  constructor <;> linarith [abs_lt.mp hs]

theorem chartPhase (hc : Fits N sample C) (i : VecZ) (hi : i ∈ areaZ C.s) :
    scaleZ N sample C * boxForm C.s.A C.s.B (offZ N sample C) (slZ N sample C) i =
    phaseAt N sample (idx C i) (liftAt C i) := by
  have ha := hc.posA
  have hb := hc.posB
  have hn := hc.nonzero
  have hx : (idx C i:ℝ) = (abscissa C i:ℝ) := by
    rw [idx,← Int.cast_natCast,Int.toNat_of_nonneg (hc.inside i hi).1.le]
  have ht : turns N sample (idx C i) = angle N sample * idx C i := by unfold turns angle; ring
  have he : scaleZ N sample C * boxForm C.s.A C.s.B (offZ N sample C) (slZ N sample C) i =
      exponentZ N sample C.o.1 C.o.2 + exponentZ N sample C.s.b C.k*i.2 +
      exponentZ N sample C.s.a C.j*i.1 := by
    simp only [boxForm,formZ,offZ,slZ,twoZ,oneZ,firstZ,secondZ,Complex.ofReal_div,
      Complex.ofReal_natCast,Complex.ofReal_intCast]
    have ha' : (C.s.A:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hb' : (C.s.B:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [mul_one,mul_add,mul_add,mul_div_cancel₀ _ hn,← mul_assoc,mul_div_cancel₀ _ hn,
      mul_assoc (exponentZ N sample C.s.b C.k),mul_div_cancel₀ _ hb']
    rw [scaleZ,mul_assoc (exponentZ N sample C.s.a C.j),mul_div_cancel₀ _ ha']
  rw [he,phaseAt,ht,hx]
  unfold exponentZ abscissa liftAt projZ
  push_cast
  ring

theorem chartMirrors (hc : Fits N sample C) :
    mirrors (residualIndices N sample C) (angle N sample) := by
  intro x hx y hy z hz hxy hyz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
  have h1 := (hc.inside p (mem_filter.mp hp).1).1
  have h2 := (hc.inside q (mem_filter.mp hq).1).1
  have h3 := (hc.inside r (mem_filter.mp hr).1).1
  have hpq : projZ C.s.a C.s.b p < projZ C.s.a C.s.b q := by
    unfold idx abscissa at *; omega
  have hqr : projZ C.s.a C.s.b q ≤ projZ C.s.a C.s.b r := by
    unfold idx abscissa at *; omega
  have hm : reflectZ p q r ∈ skipped C.s (frameChart N sample C) :=
    reflectInside hc.posA hc.size hp hq hr hpq hqr
  have he : idx C p+idx C r-idx C q = idx C (reflectZ p q r) := by
    have hu : abscissa C (reflectZ p q r) = abscissa C p+abscissa C r-abscissa C q := by
      simp only [reflectZ,abscissa,projZ]; ring
    unfold idx at *
    omega
  rw [he,chartTag hc _ (mem_filter.mp hm).1,chartTag hc _ (mem_filter.mp hp).1,
    chartTag hc _ (mem_filter.mp hr).1,chartTag hc _ (mem_filter.mp hq).1]
  exact ⟨mem_image.mpr ⟨_,hm,rfl⟩,by simp only [liftAt,projZ,reflectZ]; ring⟩
end Rectangles.Analysis.Line
