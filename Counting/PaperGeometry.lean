import SampleOrder
noncomputable section
namespace Rectangles.Analysis.Line.Paper
open Real
variable {R S m M : ℝ}

-- Projection of the centred coordinate box onto the phase axis.
theorem projectedWidth {x y a b : ℝ}
    (hu : x^2+y^2 = 1) (hv : a^2+b^2 = 1) (hd : |x*a+y*b| ≤ 2/3) :
    (|y|+|b|)^2 ≤ 10/3 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hd
  rcases le_total 0 y with hy|hy <;> rcases le_total 0 b with hb|hb <;>
    simp [abs_of_nonneg,abs_of_nonpos,hy,hb] <;> nlinarith [sq_nonneg (x+a),sq_nonneg (x-a)]

def halfSize (z : ℝ) : ℕ := ⌊19/(10*z)+1/2⌋₊
def extent (z : ℝ) := 2^Nat.clog 2 (halfSize z)

theorem halfBounds {z : ℝ} (hz : 0 < z) (hu : z < 1) :
    2 ≤ halfSize z ∧ ((extent z:ℝ)+1/2)*z ≤ 19/5 ∧ 1 ≤ extent z*z := by
  have hp : (19:ℝ)/10 < 19/(10*z) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have h2 : 2 ≤ halfSize z := Nat.le_floor (by norm_num; linarith)
  have he := Nat.pow_pred_clog_lt_self 2 (show 1 < halfSize z from h2)
  have hl := Nat.clog_pos (by decide : 1 < 2) (show 1 < halfSize z from h2)
  have ha : extent z ≤ 2*halfSize z-2 := by
    unfold extent
    rw [← Nat.succ_pred_eq_of_pos hl,pow_succ]; omega
  have hh : (extent z:ℝ)+2 ≤ 2*halfSize z := by
    exact_mod_cast (show extent z+2 ≤ 2*halfSize z by omega)
  have hb : (halfSize z:ℝ) ≤ 19/(10*z)+1/2 := Nat.floor_le (by positivity)
  have hc : 19/(10*z)+1/2 < (halfSize z:ℝ)+1 := Nat.lt_floor_add_one _
  have hx : (halfSize z:ℝ) ≤ extent z := by
    exact_mod_cast (show halfSize z ≤ extent z from Nat.le_pow_clog (by decide) _)
  have hq : 19/(10*z)*z = 19/10 := by field_simp
  refine ⟨h2,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hh hz.le,mul_le_mul_of_nonneg_right hb hz.le,hq,hz]
  · linarith only [mul_lt_mul_of_pos_right hc hz,mul_le_mul_of_nonneg_right hx hz.le,hq,hu]

theorem diskCover {z c : ℝ} {j : ℤ} (hz : 0 < z) (hc : 0 < c) (hs : 5 ≤ 9*c^2)
    (hj : |(j:ℝ)| ≤ √2/(z*c)+1/2) : |j| ≤ (extent z:ℤ) := by
  have hh : √2 ≤ 19/10*c := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith
  have ha : √2/(z*c) ≤ 19/(10*z) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hh hz.le]
  have hb : (|j|.toNat:ℝ) ≤ 19/(10*z)+1/2 := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (abs_nonneg _),Int.cast_abs]
    exact hj.trans (add_le_add_left ha _)
  have he : |j|.toNat ≤ extent z := (Nat.le_floor hb).trans (Nat.le_pow_clog (by decide) _)
  omega

theorem nearConstant {z w x y a b : ℝ}
    (hz : 0 < z) (hw : 0 < w) (hz' : z < 1) (hw' : w < 1)
    (hu : x^2+y^2 = 1) (hv : a^2+b^2 = 1) (hd : |x*a+y*b| ≤ 2/3) :
    ((extent z:ℝ)+1/2)*z*|y| + ((extent w:ℝ)+1/2)*w*|b| < 7 := by
  have hh := projectedWidth hu hv hd
  have hl := mul_le_mul_of_nonneg_right (halfBounds hz hz').2.1 (abs_nonneg y)
  have hr := mul_le_mul_of_nonneg_right (halfBounds hw hw').2.1 (abs_nonneg b)
  have he : 19/5*(|y|+|b|) < 7 := by
    apply lt_of_not_ge; intro h; have h2 := pow_le_pow_left₀ (by norm_num) h 2
    nlinarith only [hh,h2]
  linarith

theorem fourRows {d : ℝ} (hd : 0 < d) (hs : 5 ≤ 9*d^2) : √5 < 4*d := by
  apply lt_of_not_ge; intro h; have h2 := pow_le_pow_left₀ (by positivity) h 2
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)] at h2
  nlinarith

theorem uniqueLift (hR : 16 ≤ R) (hm : R^2 ≤ 2*m) : 7*(R/(2*m)) < 1/2 := by
  have hp : 0 < m := by nlinarith
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]; nlinarith

theorem nestedBand (hR : 16 ≤ R) (hm : 0 < m) (hM : R*m ≤ 2*M) :
    7*(R/(2*M))+1/m ≤ R/(2*m) := by
  have hp : 0 < M := by nlinarith
  apply le_of_mul_le_mul_right _ (show 0 < 2*M*m by positivity)
  rw [add_mul,show 7*(R/(2*M))*(2*M*m) = 7*R*m by field_simp,show 1/m*(2*M*m) = 2*M by field_simp,show R/(2*m)*(2*M*m) = R*M by field_simp]
  nlinarith only [hM,mul_le_mul_of_nonneg_right hR hp.le]

def radius (N : ℕ) := 2^((Nat.clog 2 N.sqrt + 4)/5)
theorem switch (N : ℕ) : 16 ≤ radius N ↔ 32769^2 ≤ N := by
  change 2^4 ≤ (2:ℕ)^_ ↔ _
  rw [Nat.pow_le_pow_iff_right (by decide : 1 < 2),sq,← Nat.le_sqrt]
  have he : N.sqrt ≤ 2^15 ↔ Nat.clog 2 N.sqrt ≤ 15 := (Nat.clog_le_iff_le_pow (by decide)).symm
  omega
end Rectangles.Analysis.Line.Paper
