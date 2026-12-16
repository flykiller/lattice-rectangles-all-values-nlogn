import SharedDepth
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset
open scoped Classical
variable {N s m l r : ℕ}

theorem outerX {C t W L : ℝ} {u v p : VecZ} (hc : 0 < C) (hw : 0 ≤ W) (hd : crossZ u v = 1)
    (hp : sizeZ C t u * sizeZ C t v ≤ 3*C) (hi : p ∈ tileZ C t W L u v) :
    |((decodeZ u v p).1:ℝ)-L| ≤ 12*W := by
  obtain ⟨h1,h2⟩ := mem_product.mp hi
  have he : ((decodeZ u v p).1:ℝ)-L =
      ((p.1:ℝ)-centerZ t L v)*(u.1:ℝ) + ((p.2:ℝ)- -centerZ t L u)*(v.1:ℝ) := by
    have hh : (u.1:ℝ)*v.2-(u.2:ℝ)*v.1 = 1 := by exact_mod_cast hd
    unfold decodeZ centerZ
    push_cast
    linear_combination L*hh
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hu : 0 ≤ sizeZ C t u := (abs_nonneg _).trans (le_max_left _ _)
  have hv : 0 ≤ sizeZ C t v := (abs_nonneg _).trans (le_max_left _ _)
  have hf (x : VecZ) : |(x.1:ℝ)| ≤ sizeZ C t x := le_max_left _ _
  refine (add_le_add (mul_le_mul (spanIff.mp h1) (hf u) (abs_nonneg _) (by unfold reachZ; positivity))
    (mul_le_mul (spanIff.mp h2) (hf v) (abs_nonneg _) (by unfold reachZ; positivity))).trans ?_
  rw [reachZ,reachZ,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_le_iff₀ hc]
  linarith only [mul_le_mul_of_nonneg_left hp hw]

theorem baseCorner {x d : ℝ} (h : 0 < extentZ x d) : cornerZ x d ∈ spanZ x d := by
  have hh := (dyadicExtent h).1
  unfold widthZ at hh
  rw [spanZ,cornerZ,mem_Icc]
  omega

/-- Decompose the corner around the real centre of the strip.  Each of its
two offsets is at most three halves of the corresponding dyadic width. -/
theorem cornerOffset {x d : ℝ} (h : 0 < extentZ x d) :
    |(cornerZ x d : ℝ)-x| ≤ 3/2*(extentZ x d:ℝ) := by
  have he : (⌊x+d⌋:ℝ)-⌈x-d⌉ ≤ extentZ x d := by
    exact_mod_cast (show ⌊x+d⌋-⌈x-d⌉ ≤ (extentZ x d:ℤ) by have := padded x d; unfold widthZ at *; omega)
  have ht : (1:ℝ) ≤ extentZ x d := by exact_mod_cast h
  exact (spanIff.mp (baseCorner h)).trans
    (by linarith [Int.lt_floor_add_one (x+d),Int.ceil_lt_add_one (x-d)])

def boxPhaseAt (a d : ℝ) (i : VecZ) : ℂ :=
  -((i.1:ℝ)*d:ℝ) + ((a*i.1-(i.2:ℝ))*(2*π):ℝ)*Complex.I

def midPhase (a d t L : ℝ) : ℂ :=
  -(L*d:ℝ) + ((a-t)*L*(2*π):ℝ)*Complex.I

private theorem fromCentre {u v : VecZ} (hd : crossZ u v = 1) (a d t L : ℝ) (p : VecZ) :
    boxPhaseAt a d (decodeZ u v p) =
      midPhase a d t L + ((↑p.1-centerZ t L v:ℝ):ℂ)*boxPhaseAt a d u +
        ((↑p.2- -centerZ t L u:ℝ):ℂ)*boxPhaseAt a d v := by
  have hh : (u.1:ℝ)*v.2-(u.2:ℝ)*v.1 = 1 := by exact_mod_cast hd
  apply Complex.ext <;> simp [boxPhaseAt,midPhase,decodeZ,centerZ]
  · linear_combination -L*d*hh
  · linear_combination L*(a-t)*(2*π)*hh

private theorem axisContribution {G x d : ℝ} {z : ℂ} (h : 0 < extentZ x d)
    (hz : ‖z*(extentZ x d:ℂ)‖ ≤ G) :
    ‖((↑(cornerZ x d)-x:ℝ):ℂ)*z‖ ≤ 3/2*G := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [norm_mul,Complex.norm_natCast] at hz
  linarith only [mul_le_mul_of_nonneg_right (cornerOffset h) (norm_nonneg z),hz]

set_option maxHeartbeats 600000 in
theorem cornerControl {a G : ℝ} (hm : 0 < m) (ht : m ≤ ceilingScale N)
    (hl : l ≤ N.sqrt) (he : enabled N s m l r)
    (ha : |a - middle N s m| * (N.sqrt:ℝ) ≤ (uniformPlan N m).H/16)
    (hu : let T := tileChart N s m l r
          ‖boxPhaseAt a (depth N) (T.s.a,T.j)*T.s.A‖ ≤ G)
    (hv : let T := tileChart N s m l r
          ‖boxPhaseAt a (depth N) (T.s.b,T.k)*T.s.B‖ ≤ G) :
    let T := tileChart N s m l r
    let x := boxPhaseAt a (depth N) T.o
    ‖x‖ ≤ (N.sqrt:ℝ)*depth N + (uniformPlan N m).H/2 + 3*G ∧
    |x.re| ≤ ((N.sqrt:ℝ)+12*windowZ N m)*depth N := by
  intro T x
  let t := middle N s m
  let H := (uniformPlan N m).H
  let b := basisZ N m t
  have hc : 0 < factorZ m := zero_lt_one.trans_le (factorPos hm)
  have hw : 0 ≤ windowZ N m := by unfold windowZ growthR; positivity
  have hd : 0 ≤ depth N := by unfold depth; positivity
  have hl' : (l:ℝ) ≤ N.sqrt := by exact_mod_cast hl
  obtain ⟨hdet,hb⟩ := basisBound hm (ht.trans (capBound N)) t
  constructor
  · have hm' : ‖midPhase a (depth N) t l‖ ≤ (N.sqrt:ℝ)*depth N + H/2 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [midPhase,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,
        neg_zero,add_zero,zero_add,abs_neg,abs_mul,abs_of_nonneg hd,
        abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) l),abs_of_pos (by positivity : 0 < 2*π)]
      apply add_le_add (mul_le_mul_of_nonneg_right hl' hd)
      have hd' : |a-t| * (l:ℝ) ≤ H/16 :=
        (mul_le_mul_of_nonneg_left hl' (abs_nonneg _)).trans ha
      exact (mul_le_mul_of_nonneg_left (by linarith [pi_lt_d4] : 2*π ≤ 8)
        (by positivity : 0 ≤ |a-t| * (l:ℝ))).trans (by linarith)
    have h1 := axisContribution (z:=boxPhaseAt a (depth N) b.1) he.1 hu
    have h2 := axisContribution (z:=boxPhaseAt a (depth N) b.2) he.2.1 hv
    change ‖boxPhaseAt a (depth N) (decodeZ b.1 b.2 (cornerPair N s m l))‖ ≤ _
    rw [fromCentre hdet a (depth N) t l]
    refine (norm_add_le_of_le (norm_add_le_of_le hm' h1) h2).trans_eq ?_
    unfold H
    ring
  · have hg : cornerPair N s m l ∈ groupTile N s m l :=
      mem_product.mpr ⟨baseCorner he.1,baseCorner he.2.1⟩
    have ho : |(T.o.1:ℝ)-l| ≤ 12*windowZ N m := outerX hc hw hdet hb hg
    have hx : |(T.o.1:ℝ)| ≤ (N.sqrt:ℝ)+12*windowZ N m := by
      have hh := abs_sub_le (T.o.1:ℝ) l 0
      rw [sub_zero,sub_zero,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) l)] at hh
      linarith only [ho,hh,hl']
    simp only [x,boxPhaseAt,Complex.add_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_I_re,
      Complex.ofReal_im,neg_zero,add_zero,abs_neg,abs_mul,abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_right hx hd

theorem cornerBounds (hN : 2 ≤ N) (hm : 0 < m) (ht : m ≤ ceilingScale N)
    (hl : l ≤ N.sqrt) (he : enabled N s m l r) :
    let T := tileChart N s m l r
    let x := exponentZ N s T.o.1 T.o.2
    ‖x‖ ≤ (N.sqrt:ℝ)*depth N + (uniformPlan N m).H/2 + 3*‖scaleZ N s (orientZ N s T)‖ ∧
    |x.re| ≤ ((N.sqrt:ℝ)+12*windowZ N m)*depth N := by
  intro T x
  let t := middle N s m
  let H := (uniformPlan N m).H
  let K := (N.sqrt:ℝ)
  have hz : |angle N s - t| * K ≤ H/16 := by
    have hu := driftBound hN s (le_refl N.sqrt) hm
    rw [← middleEq,abs_sub_comm] at hu
    rw [← abs_of_nonneg (show 0 ≤ K by unfold K; positivity),← abs_mul,sub_mul]
    change |angle N s * N.sqrt - t*N.sqrt| ≤ H/16
    rw [show angle N s * N.sqrt = turns N s N.sqrt by unfold angle turns; ring]
    exact hu
  have hu : ‖scaleZ N s T‖ ≤ ‖scaleZ N s (orientZ N s T)‖ := by
    unfold orientZ
    split
    · rename_i h; exact h.le
    · exact le_rfl
  have hv : ‖scaleZ N s (transposeZ T)‖ ≤ ‖scaleZ N s (orientZ N s T)‖ := by
    unfold orientZ
    split
    · exact le_rfl
    · rename_i h; exact not_lt.mp h
  exact cornerControl hm ht hl he hz hu hv

end Rectangles.Analysis.Line
