import SampleKernel
import SampleRow
noncomputable section
namespace Rectangles.Analysis.Line.Nodal
set_option maxRecDepth 8192
open scoped Classical
open Far Safe Real Finset
open scoped Classical
variable {N : ℕ} {sample : ℝ}
def exponentZ (N : ℕ) (sample : ℝ) (u v : ℤ) : ℂ :=
  -((u:ℝ)*depth N:ℝ) + ((angle N sample*u - (v:ℝ))*(2*π):ℝ)*Complex.I
def scaleZ (N : ℕ) (sample : ℝ) (C : ChartZ) :=
  exponentZ N sample C.s.a C.j * C.s.A
def offZ (N : ℕ) (sample : ℝ) (C : ChartZ) :=
  exponentZ N sample C.o.1 C.o.2 / scaleZ N sample C
def slZ (N : ℕ) (sample : ℝ) (C : ChartZ) :=
  exponentZ N sample C.s.b C.k * C.s.B / scaleZ N sample C
def frameChart (N : ℕ) (sample : ℝ) (C : ChartZ) :=
  boxFrame N C.s.A C.s.B (offZ N sample C) (slZ N sample C)
def residualIndices (N : ℕ) (sample : ℝ) (C : ChartZ) :=
  (skipped C.s (frameChart N sample C)).image (idx C)

structure Fits (N : ℕ) (sample : ℝ) (C : ChartZ) : Prop where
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
  have ht : turns N sample (idx C i) = angle N sample * idx C i := by rfl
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
  have ht : turns N sample (idx C i) = angle N sample * idx C i := by rfl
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
theorem weightChart (hc : Fits N sample C) (i : VecZ) (hi : i ∈ areaZ C.s) (p : Bool) :
    linearWt axesZ (weightZ N C p) i = wt N p (idx C i) := by
  have he : (idx C i:ℂ) = (abscissa C i:ℂ) := by
    rw [idx,← Int.cast_natCast,Int.toNat_of_nonneg (hc.inside i hi).1.le]
  cases p <;> simp [linearWt,axesZ,weightZ,Fin.sum_univ_succ,oneZ,wt,he,abscissa,projZ]
  ring

def mainRead (N : ℕ) (sample : ℝ) (C : ChartZ) (w p : Bool) :=
  linearRead C.s (frameChart N sample C) axesZ (weightZ N C p) w (growthR N)
    (diffZ N (offZ N sample C)) (diffZ N (slZ N sample C)) (scaleZ N sample C)

theorem mainBudget (hfast : 2^32 ≤ N) (hc : Fits N sample C) (w p : Bool) :
    let T := retained C.s (frameChart N sample C)
    ‖mainRead N sample C w p - ∑ i ∈ T, targetRow N sample w p (idx C i)‖ ≤
      T.card * (tolerance N sample / N.sqrt) := by
  have hN : 2 ≤ N := by omega
  let a := offZ N sample C
  let b := slZ N sample C
  let h := scaleZ N sample C
  have hh (i : VecZ) (hi : i ∈ areaZ C.s) :
      ‖oneZ i‖ ≤ 1 ∧ ‖secondZ C.s.B i‖ ≤ 1 ∧ ‖linearWt axesZ (weightZ N C p) i‖ ≤ 1 ∧
      1/(N:ℝ) ≤ ‖h*boxForm C.s.A C.s.B a b i‖ ∧
      ‖h*boxForm C.s.A C.s.B a b i‖ ≤ 1/(16*growthR N) := by
    obtain ⟨hl,hr,hu⟩ := hc.inside i hi
    rw [weightChart hc i hi p,chartPhase hc i hi]
    exact ⟨by simp [oneZ],secondSmall (mem_filter.mp hi).1,wtBound _ _ hr,
      minPhase hN _ (by unfold idx; omega) _,hu⟩
  have he := meshBudget hfast sample C.s oneZ (secondZ C.s.B) (firstZ C.s.A)
    axesZ (weightZ N C p) w a b h hh
  intro T
  have ht : ∑ i ∈ T, targetRow N sample w p (idx C i) =
      ∑ i ∈ T, linearWt axesZ (weightZ N C p) i * kernel w (h*boxForm C.s.A C.s.B a b i) := by
    apply sum_congr rfl
    intro i hi
    have hu : i ∈ areaZ C.s := (mem_filter.mp hi).1
    rw [weightChart hc i hu p,chartPhase hc i hu,kernel,phaseEq,targetRow,source,kernel]
  rw [ht]
  exact he
def chartRead (N : ℕ) (sample : ℝ) (C : ChartZ) (w p : Bool) :=
  mainRead N sample C w p + stripValue N sample w p (residualIndices N sample C)

set_option maxHeartbeats 800000 in
theorem chartBudget (hfast : 2^32 ≤ N) (hc : Fits N sample C) (w p : Bool) :
    ‖chartRead N sample C w p - ∑ i ∈ chartSet C, targetRow N sample w p i‖ ≤
      (chartSet C).card * (tolerance N sample / N.sqrt) := by
  let F := frameChart N sample C
  let U := retained C.s F
  let V := skipped C.s F
  have hv : V ⊆ areaZ C.s := filter_subset _ _
  have hin : Set.InjOn (idx C) ↑V := hc.distinct.mono (by exact hv)
  have he (i : ℕ) (hi : i ∈ residualIndices N sample C) :
      0 < i ∧ i ≤ N.sqrt ∧ ‖phaseAt N sample i (tag (angle N sample) i)‖ ≤ 1/(16*growthR N) := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨hl,hr,hu⟩ := hc.inside j (hv hj)
    rw [chartTag hc _ (hv hj)]
    exact ⟨by unfold idx; omega,hr,hu⟩
  have hrow := mirrorsError hfast (chartMirrors hc) he w p
  have hrs : residualIndices N sample C = V.image (idx C) := rfl
  rw [hrs,sum_image hin,card_image_of_injOn hin] at hrow
  have hh : V = areaZ C.s \ U := by
    ext i
    simp only [V,U,skipped,retained,mem_sdiff,mem_filter]; tauto
  have hs : U ⊆ areaZ C.s := filter_subset _ _
  have hc' : U.card+V.card = (areaZ C.s).card := by
    rw [hh,add_comm,card_sdiff_add_card_eq_card hs]
  let g := fun i => targetRow N sample w p (idx C i)
  have heq : ∑ i ∈ chartSet C, targetRow N sample w p i = (∑ i ∈ U, g i) + ∑ i ∈ V, g i := by
    rw [chartSet,sum_image hc.distinct,hh,add_comm,sum_sdiff hs]
  have hcard : (chartSet C).card = U.card + V.card := by
    rw [chartSet,card_image_of_injOn hc.distinct,hc']
  rw [heq,hcard,Nat.cast_add,add_mul,chartRead,add_sub_add_comm]
  exact norm_add_le_of_le (mainBudget hfast hc w p) hrow
variable {s : ℝ}
def orientZ (N : ℕ) (s : ℝ) (C : ChartZ) :=
  if ‖scaleZ N s C‖ < ‖scaleZ N s (transposeZ C)‖ then transposeZ C else C
theorem flipFits (hc : Fits N s C) (hn : scaleZ N s (transposeZ C) ≠ 0) :
    Fits N s (transposeZ C) := by
  refine ⟨hc.posB,hc.posA,?_,hn,?_,?_⟩
  · exact (mul_comm _ _).le.trans hc.size
  · intro i hi j hj h
    rw [indexFlip,indexFlip] at h
    exact Prod.swap_injective (hc.distinct ((areaFlip C i).mp hi) ((areaFlip C j).mp hj) h)
  · intro i hi
    have ht := hc.inside _ ((areaFlip C i).mp hi)
    have h1 : abscissa (transposeZ C) i = abscissa C i.swap := by
      simp only [abscissa,projZ,transposeZ,Prod.fst_swap,Prod.snd_swap,add_comm (C.s.b*i.1)]
    have h2 : liftAt (transposeZ C) i = liftAt C i.swap := by
      simp only [liftAt,projZ,transposeZ,Prod.fst_swap,Prod.snd_swap,add_comm (C.k*i.1)]
    rw [h1,h2,indexFlip]
    exact ht

theorem orientFits (hc : Fits N s C) : Fits N s (orientZ N s C) := by
  unfold orientZ
  split
  · rename_i h
    exact flipFits hc (norm_pos_iff.mp ((norm_nonneg _).trans_lt h))
  · exact hc

theorem orientSet (N : ℕ) (s : ℝ) (C : ChartZ) : chartSet (orientZ N s C) = chartSet C := by
  unfold orientZ
  split
  · exact flipSet _
  · rfl

theorem dominant (N : ℕ) (s : ℝ) (C : ChartZ) :
    ‖scaleZ N s (transposeZ (orientZ N s C))‖ ≤ ‖scaleZ N s (orientZ N s C)‖ := by
  unfold orientZ
  split
  · rename_i h; exact h.le
  · rename_i h; exact not_lt.mp h
theorem determinantScale (N : ℕ) (s : ℝ) (u v : VecZ) (h : crossZ u v = 1) (A B : ℕ) :
    let a := exponentZ N s u.1 u.2 * A
    let b := exponentZ N s v.1 v.2 * B
    (2*π)*(A:ℝ)*B = a.im*(v.1:ℝ)*B - b.im*(u.1:ℝ)*A := by
  have hd : (u.1:ℝ)*v.2-(u.2:ℝ)*v.1 = 1 := by exact_mod_cast h
  simp [exponentZ,Complex.mul_im]
  linear_combination -(2*π*A*B)*hd

end Rectangles.Analysis.Line.Nodal
