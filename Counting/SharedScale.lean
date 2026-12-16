import SharedPivot
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset
open scoped Classical
variable {N s m l r : ℕ}

theorem extentLower {x d : ℝ} (h : 0 < extentZ x d) :
    d ≤ 2*(extentZ x d:ℝ) := by
  have he : (⌊x+d⌋:ℝ)-⌈x-d⌉ ≤ extentZ x d := by
    exact_mod_cast (show ⌊x+d⌋-⌈x-d⌉ ≤ (extentZ x d:ℤ) by have := padded x d; unfold widthZ at *; omega)
  have ht : (1:ℝ) ≤ extentZ x d := by exact_mod_cast h
  linarith [Int.lt_floor_add_one (x+d),Int.ceil_lt_add_one (x-d)]

theorem widthFormula (hm : 0 < m) (t : ℝ) (v : VecZ) :
    reachZ (factorZ m) t (windowZ N m) v = 2*(uniformPlan N m).H*sizeZ (factorZ m) t v := by
  unfold reachZ factorZ windowZ uniformPlan
  dsimp only
  field_simp
  ring

theorem axisControl {x t : ℝ} {u v : VecZ} (hm : 0 < m)
    (hu : 0 < extentZ x (reachZ (factorZ m) t (windowZ N m) v))
    (hb : sizeZ (factorZ m) t u * sizeZ (factorZ m) t v ≤ 3*factorZ m) :
    let A : ℝ := extentZ x (reachZ (factorZ m) t (windowZ N m) v)
    (uniformPlan N m).H * |(v.1:ℝ)| ≤ A ∧ A * |(u.1:ℝ)| ≤ 24*windowZ N m := by
  intro A
  have hp : 0 < (uniformPlan N m).H := by unfold uniformPlan; dsimp; unfold growthR; positivity
  have he := extentLower hu
  have hh := spanExtent hu
  change _ ≤ 2*A at he
  change A + 1 ≤ _ at hh
  rw [widthFormula hm] at he hh
  have hv : |(v.1:ℝ)| ≤ sizeZ (factorZ m) t v := le_max_left _ _
  have hx : |(u.1:ℝ)| ≤ sizeZ (factorZ m) t u := le_max_left _ _
  have hw : (uniformPlan N m).H*factorZ m = windowZ N m := by
    unfold uniformPlan factorZ windowZ
    dsimp only; field_simp; ring
  constructor
  · linarith only [he,mul_le_mul_of_nonneg_left hv hp.le]
  · have hs := (abs_nonneg _).trans hx
    refine (mul_le_mul_of_nonneg_left hx (by unfold A; positivity)).trans ?_
    rw [← hw]
    linarith only [hs,mul_le_mul_of_nonneg_right hh hs,mul_le_mul_of_nonneg_left hb hp.le]

theorem determinantScale (N s : ℕ) (u v : VecZ) (h : crossZ u v = 1) (A B : ℕ) :
    let a := exponentZ N s u.1 u.2 * A
    let b := exponentZ N s v.1 v.2 * B
    (2*π)*(A:ℝ)*B = a.im*(v.1:ℝ)*B - b.im*(u.1:ℝ)*A := by
  have hd : (u.1:ℝ)*v.2-(u.2:ℝ)*v.1 = 1 := by exact_mod_cast h
  simp [exponentZ,Complex.mul_im]
  linear_combination -(2*π*A*B)*hd

theorem scaleFloor (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (he : enabled N s m l r) :
    let C := orientZ N s (tileChart N s m l r)
    3*(uniformPlan N m).H ≤ ‖scaleZ N s C‖ ∧
    |(scaleZ N s C).re| ≤ 24*windowZ N m*depth N ∧
    |(scaleZ N s (transposeZ C)).re| ≤ 24*windowZ N m*depth N := by
  let T := tileChart N s m l r
  let b := basisZ N m (middle N s m)
  let H := (uniformPlan N m).H
  let a := scaleZ N s T
  let c := scaleZ N s (transposeZ T)
  have hh : 0 < H := by unfold H uniformPlan; dsimp; unfold growthR; positivity
  have hd : 0 ≤ depth N := by unfold depth; positivity
  have ha : 0 < (T.s.A:ℝ) := by exact_mod_cast he.1
  have hb : 0 < (T.s.B:ℝ) := by exact_mod_cast he.2.1
  obtain ⟨hd',hp⟩ := basisBound hm hk (middle N s m)
  have h1 : H*|(T.s.b:ℝ)| ≤ T.s.A ∧ (T.s.A:ℝ)*|(T.s.a:ℝ)| ≤ 24*windowZ N m :=
    axisControl hm he.1 hp
  rw [mul_comm] at hp
  have h2 : H*|(T.s.a:ℝ)| ≤ T.s.B ∧ (T.s.B:ℝ)*|(T.s.b:ℝ)| ≤ 24*windowZ N m :=
    axisControl hm he.2.1 hp
  have ht : 2*π*T.s.A*T.s.B = a.im*(T.s.b:ℝ)*T.s.B - c.im*(T.s.a:ℝ)*T.s.A :=
    determinantScale N s b.1 b.2 hd' _ _
  have hx : 2*π*T.s.A*T.s.B ≤ |a.im| *|(T.s.b:ℝ)| *T.s.B + |c.im| *|(T.s.a:ℝ)| *T.s.A := by
    rw [ht]
    refine (le_abs_self _).trans ((abs_sub _ _).trans_eq ?_)
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hb]
  have low (G : ℝ) (hu : ‖a‖ ≤ G) (hv : ‖c‖ ≤ G) : 3*H ≤ G := by
    have hu' := (Complex.abs_im_le_norm _).trans hu
    have hv' := (Complex.abs_im_le_norm _).trans hv
    have hg : 0 ≤ G := (norm_nonneg _).trans hu
    apply le_of_mul_le_mul_right _ (show 0 < 2*(T.s.A:ℝ)*T.s.B by positivity)
    linarith only [mul_le_mul_of_nonneg_left hx hh.le,
      mul_le_mul_of_nonneg_right (mul_le_mul hu' h1.1 (by positivity) hg) hb.le,
      mul_le_mul_of_nonneg_right (mul_le_mul hv' h2.1 (by positivity) hg) ha.le,
      mul_le_mul_of_nonneg_right (show 6 ≤ 2*π by linarith [pi_gt_d4]) (show 0 ≤ H*T.s.A*T.s.B by positivity)]
  have up (u v : ℤ) (A : ℕ) (h : (A:ℝ)*|(u:ℝ)| ≤ 24*windowZ N m) :
      |(exponentZ N s u v * (A:ℂ)).re| ≤ 24*windowZ N m*depth N := by
    simp [exponentZ,Complex.mul_re,abs_mul,abs_of_nonneg hd]
    linarith only [mul_le_mul_of_nonneg_right h hd]
  intro C
  unfold C orientZ
  split
  · rename_i h; exact ⟨low _ h.le le_rfl,up _ _ _ h2.2,up _ _ _ h1.2⟩
  · rename_i h; exact ⟨low _ le_rfl (not_lt.mp h),up _ _ _ h1.2,up _ _ _ h2.2⟩

end Rectangles.Analysis.Line
