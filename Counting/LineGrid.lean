import Nested
noncomputable section
namespace Rectangles.Analysis.Line
open Far Finset Metric Polynomial
open scoped Classical
variable {B R : ℝ} {z : ℂ} {k d : ℕ}

def pivot (z : ℂ) := max 1 (max |z.re| |z.im|)
def mesh (B R : ℝ) := B/(128*R)
def snap (h t : ℝ) := (round (t/h) : ℝ)*h
def center (B R : ℝ) (z : ℂ) : ℂ := ⟨snap (mesh B R) z.re,snap (mesh B R) z.im⟩

theorem snapBound {h : ℝ} (hh : 0 < h) (t : ℝ) : |snap h t - t| ≤ h/2 := by
  have he := mul_le_mul_of_nonneg_right (abs_sub_round (t/h)) hh.le
  rw [← abs_of_pos hh,← abs_mul,sub_mul,abs_of_pos hh,div_mul_cancel₀ _ hh.ne'] at he
  rw [snap,abs_sub_comm]
  linarith

theorem displacement (hb : 0 < B) (hr : 1 ≤ R) (z : ℂ) :
    dist z (center B R z) ≤ mesh B R := by
  have hp : 0 < R := by linarith
  have hh : 0 < mesh B R := by unfold mesh; positivity
  rw [dist_comm,dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re,Complex.sub_im,center]
  linarith [snapBound hh z.re,snapBound hh z.im]

theorem addressBound {t : ℝ} (hb : 0 < B) (hr : 1 ≤ R) (ht : |t| < 2*B) :
    |(round (t/mesh B R) : ℝ)| ≤ 257*R := by
  have hp : 0 < R := by linarith
  have hh : 0 < mesh B R := by unfold mesh; positivity
  have he : |t/mesh B R| ≤ 256*R := by
    rw [abs_div,abs_of_pos hh,div_le_iff₀ hh,mesh]
    exact ht.le.trans_eq (by field_simp; ring)
  exact (le_abs_self _).trans (by
    rw [abs_abs]
    have h := abs_sub_round (t/mesh B R)
    rw [abs_le] at he h ⊢
    constructor <;> linarith)

theorem sep (hz : -1/2 ≤ z.re) (hk : 1 ≤ k) :
    pivot z ≤ 3*‖z+k‖ := by
  have h := (le_abs_self _).trans (Complex.abs_re_le_norm (z+k))
  rw [Complex.add_re,Complex.natCast_re] at h
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hh := norm_sub_le (z+k) (k:ℂ)
  rw [add_sub_cancel_right,Complex.norm_natCast] at hh
  exact max_le (by linarith) (max_le
    ((Complex.abs_re_le_norm z).trans (by linarith))
    ((Complex.abs_im_le_norm z).trans (by linarith)))

def pole (k d : ℕ) (u : ℂ) := ((u + k)^d)⁻¹
def nodes (B R : ℝ) (a : ℂ) (i : Fin 94) := a + (mesh B R:ℂ)*Wide.fixed i

theorem neighborhood (hb : 0 < B) (hr : 1 ≤ R) (hs : B ≤ pivot z)
    (hz : -1/2 ≤ z.re) (hk : 1 ≤ k) {u : ℂ}
    (hu : dist u (center B R z) ≤ B/16) :
    ‖z+k‖/2 ≤ ‖u+k‖ := by
  have ht := dist_triangle z (center B R z) u
  rw [dist_comm (center B R z) u] at ht
  have ha := displacement hb hr z
  have he : mesh B R ≤ B/128 := by
    unfold mesh
    exact div_le_div₀ hb.le le_rfl (by norm_num) (by linarith)
  have hx := norm_sub_norm_le (z+k) (u+k)
  rw [add_sub_add_right_eq_sub,← dist_eq_norm] at hx
  linarith only [hx,ht,hu,ha,he,hs,hb,sep hz hk]

def approx (B R : ℝ) (z : ℂ) (k d : ℕ) :=
  let v := nodes B R (center B R z)
  (Lagrange.interpolate univ v (pole k d ∘ v)).eval z

theorem pointError (hb : 0 < B) (hr : 1 ≤ R) (hs : B ≤ pivot z)
    (hz : -1/2 ≤ z.re) (hk : 1 ≤ k) (d : ℕ) :
    ‖approx B R z k d - pole k d z‖ ≤ 2*(1/(2*R))^94 * (2/‖z+k‖)^d := by
  have hp : 0 < R := by linarith
  have hh : 0 < mesh B R := by unfold mesh; positivity
  have hm : 4*R*mesh B R = B/32 := by unfold mesh; field_simp; ring
  have hm' : mesh B R ≤ B/32 := by nlinarith
  have hq : 0 < ‖z+k‖ := by linarith only [hs,hb,sep hz hk]
  let a := center B R z
  let v := nodes B R a
  have hi : Function.Injective v := by
    intro i j h
    exact Wide.distinct (mul_left_cancel₀ (by exact_mod_cast hh.ne' : (mesh B R:ℂ) ≠ 0)
      (add_left_cancel h))
  have hv (i) : dist (v i) a ≤ mesh B R := by
    unfold v nodes
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
    exact mul_le_of_le_one_right hh.le (Wide.inside _)
  have he (u : ℂ) (hu : u ∈ closedBall a (B/16)) : ‖z+k‖/2 ≤ ‖u+k‖ :=
    neighborhood hb hr hs hz hk (mem_closedBall.mp hu)
  have hd : DifferentiableOn ℂ (pole k d) (closedBall a (B/16)) := by
    refine ((differentiableOn_id.add (differentiableOn_const (k:ℂ))).pow d).inv ?_
    intro u hu
    exact pow_ne_zero _ (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (he u hu)))
  have hF (u : ℂ) (hu : u ∈ sphere a (B/16)) : ‖pole k d u‖ ≤ (2/‖z+k‖)^d := by
    rw [pole,norm_inv,norm_pow,← inv_pow,← inv_div]
    exact pow_le_pow_left₀ (by positivity)
      (inv_anti₀ (by positivity) (he _ (sphere_subset_closedBall hu))) d
  have h1 : 0 < B/16 - mesh B R := by linarith
  have h2 : (B/16)/(B/16-mesh B R) ≤ 2 := by rw [div_le_iff₀ h1]; linarith
  have h3 : 2*mesh B R/(B/16-mesh B R) ≤ 1/(2*R) := by
    rw [div_le_div_iff₀ h1 (by positivity)]
    linarith
  refine (contour _ hd (by positivity) hF hi hh.le (by linarith) (displacement hb hr z) hv).trans ?_
  rw [show ∀ x y t u : ℝ, x * (y * (t⁻¹*u)) = x/t*y*u by intros; ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul h2 (pow_le_pow_left₀ (by positivity) h3 _) (by positivity) (by norm_num)) (by positivity)
