import ClippedDrift
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset
open scoped Classical
variable {N s m l r : ℕ}

theorem scaleNonzero (hN : 2 ≤ N) (hm : 0 < m) (hk : m ≤ 2*N.sqrt)
    (ha : 0 < (tileChart N s m l r).s.A) :
    scaleZ N s (tileChart N s m l r) ≠ 0 := by
  let C := tileChart N s m l r
  let b := basisZ N m (middle N s m)
  have he : C.s.a*b.2.2-C.j*b.2.1 = 1 := (basisBound hm hk _).1
  have hg : 0 < grid N := by have := (gridBounds N hN).1; omega
  have hd : 0 < depth N := by unfold depth; positivity
  apply mul_ne_zero _ (by exact_mod_cast ha.ne')
  intro hz
  change exponentZ N s C.s.a C.j = 0 at hz
  have hx := congrArg Complex.re hz
  simp only [exponentZ,Complex.add_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_I_re,
    Complex.ofReal_im,neg_zero,add_zero,Complex.zero_re,neg_eq_zero,mul_eq_zero,
    hd.ne',or_false,Int.cast_eq_zero] at hx
  have hy := congrArg Complex.im hz
  simp [exponentZ,hx,Real.pi_ne_zero] at hy
  simp [hx,hy] at he

def enabled (N s m l r : ℕ) :=
  let C := tileChart N s m l r
  0 < C.s.A ∧ 0 < C.s.B ∧ r-l ≤ 2*rad N*m ∧
  (r:ℝ)*depth N + (29/4)*(uniformPlan N m).H*(2*π) ≤ 1/(16*growthR N)

theorem tileFits (hN : 2 ≤ N) (hr : r ≤ N.sqrt) (hm : 0 < m) (hk : m ≤ 2*N.sqrt)
    (he : enabled N s m l r) : Fits N s (tileChart N s m l r) := by
  obtain ⟨ha,hb,hlen,hh⟩ := he
  let C := tileChart N s m l r
  have hg : 1 ≤ growthR N := one_le_pow₀ (by norm_num)
  have hp : 0 < growthR N := by linarith
  have hx (i : VecZ) (hi : i ∈ areaZ C.s) :
      0 < abscissa C i ∧ idx C i ≤ r ∧
      |turns N s (idx C i)-liftAt C i| ≤ (29/4)*(uniformPlan N m).H := by
    have ht := (clipIff i).mp hi
    have hlo : 0 < abscissa C i := lt_of_le_of_lt (Int.natCast_nonneg _) ht.2.1
    have hhi : idx C i ≤ r := by
      unfold idx
      exact Int.toNat_le.mpr ht.2.2
    refine ⟨hlo,hhi,?_⟩
    have hd := driftBound hN s (hhi.trans hr) hm
    rw [← middleEq,abs_sub_comm] at hd
    have hw := clippedTileDrift hm hk ha hb hlen i hi
    have hh' : 0 < (uniformPlan N m).H := by unfold uniformPlan; dsimp; positivity
    refine (abs_sub_le _ (middle N s m * idx C i) _).trans ?_
    change |middle N s m * idx C i - liftAt C i| ≤ _ at hw
    linarith only [hd,hw,hh']
  have hsmall : (29/4)*(uniformPlan N m).H < 1/2 := by
    have hu : 1/(16*growthR N) < 1/2 := by rw [div_lt_iff₀ (by positivity)]; linarith
    have hd : 0 ≤ (r:ℝ)*depth N := by unfold depth; positivity
    have hr' : 0 ≤ (29/4)*(uniformPlan N m).H := by unfold uniformPlan; dsimp; positivity
    have hx' := mul_le_mul_of_nonneg_left (show 1 ≤ 2*π by linarith [pi_gt_d4]) hr'
    linarith
  have hm' (i : VecZ) (hi : i ∈ areaZ C.s) : |turns N s (idx C i)-liftAt C i| < 1/2 :=
    (hx i hi).2.2.trans_lt hsmall
  refine ⟨ha,hb,?_,scaleNonzero hN hm hk ha,?_,?_⟩
  · have hh' := tileSpace hm hk ha hb
    dsimp only at hh'
    rw [gridCard] at hh'
    rw [← radEq]
    exact_mod_cast (show C.s.A*C.s.B ≤ 192*rad N^2 from
      (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)).trans hh')
  · intro i hi j hj hij
    change i ∈ areaZ C.s at hi
    change j ∈ areaZ C.s at hj
    change idx C i = idx C j at hij
    have hf : abscissa C i = abscissa C j := by
      have := (hx i hi).1
      have := (hx j hj).1
      unfold idx at hij
      omega
    have hl : liftAt C i = liftAt C j := by
      have h1 := abs_lt.mp (hm' i hi)
      rw [hij] at h1
      have h2 := abs_lt.mp (hm' j hj)
      have hd : |liftAt C i-liftAt C j| < 1 := by
        exact_mod_cast (show |(liftAt C i:ℝ)-liftAt C j| < 1 by rw [abs_lt]; constructor <;> linarith)
      have := abs_lt.mp hd
      omega
    let b := basisZ N m (middle N s m)
    have h1 : decodeZ b.1 b.2 i = decodeZ b.1 b.2 j := by
      have h2 : projZ C.s.a C.s.b i = projZ C.s.a C.s.b j := add_left_cancel hf
      have h3 : projZ C.j C.k i = projZ C.j C.k j := add_left_cancel hl
      unfold projZ at h2 h3
      simp only [decodeZ,mul_comm i.1,mul_comm i.2,mul_comm j.1,mul_comm j.2]
      exact Prod.ext h2 h3
    have hh' : crossZ b.1 b.2 = 1 := (basisBound hm hk _).1
    rw [← encodeDecode hh' i,← encodeDecode hh' j,h1]
  · intro i hi
    obtain ⟨h1,h2,h3⟩ := hx i hi
    refine ⟨h1,h2.trans hr,?_⟩
    have hd : 0 ≤ depth N := by unfold depth; positivity
    have ht := mul_le_mul_of_nonneg_right (show (idx C i:ℝ) ≤ r by exact_mod_cast h2) hd
    rw [phaseAt]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_real,Real.norm_eq_abs,abs_mul _ (2*π),abs_of_pos (by positivity : 0 < 2*π),
      abs_of_nonneg (by positivity : 0 ≤ (idx C i:ℝ)*depth N)]
    exact (add_le_add ht (mul_le_mul_of_nonneg_right h3 (by positivity))).trans hh
end Rectangles.Analysis.Line
