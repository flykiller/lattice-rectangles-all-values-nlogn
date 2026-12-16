import FastCatalogArithmetic
import FastPoleCore
import FastCenterBudget
namespace Rectangles.Analysis.Digits.Fast.Interp
open Line Line.Fixed Safe Far Finset
open Series (asC Fraction)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s n k d b : ℕ}


theorem offEq (N a : ℕ) (u D : ℤ) (hd : 0 < D) :
    (off N u (D*2^a):ℝ)/((D*2^a:ℤ):ℝ) =
      ((u:ℝ)/D - Line.snap (mesh (2^a) (growthR N)) ((u:ℝ)/D))/mesh (2^a) (growthR N) := by
  have hx : (0:ℝ) < D := by exact_mod_cast hd
  have hr : 0 < (Short.radius N:ℝ) := by unfold Short.radius; positivity
  have he : (Short.radius N:ℝ) = growthR N := radEq N
  rw [← he]
  have hc : nearest (u*128*Short.radius N) (D*2^a) =
      round ((u:ℝ)/D / mesh (2^a) (Short.radius N)) := by
    rw [nearestEq _ _ (by positivity),mesh]
    congr 1
    push_cast
    field_simp
  simp only [off,hc,Line.snap,mesh,Int.cast_sub,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat,Int.cast_natCast]
  field_simp

theorem pointEq (N : ℕ) {f : Fraction} (h : 0 < f.den) :
    let z := Series.val f
    Series.val (normalized N f) =
      (z - Line.center (Line.scale z) (growthR N) z) / (mesh (Line.scale z) (growthR N):ℂ) := by
  dsimp only
  unfold normalized
  rw [Series.levelEq h]
  apply Complex.ext
  · rw [Complex.div_ofReal_re, Complex.sub_re]
    exact offEq N _ _ _ h
  · rw [Complex.div_ofReal_im, Complex.sub_im]
    exact offEq N _ _ _ h

theorem meshPos (N : ℕ) (z : ℂ) : 0 < mesh (Line.scale z) (growthR N) := by
  have hp := (Line.scaleBounds z).1
  unfold mesh growthR
  positivity

theorem unitBound (N : ℕ) {f : Fraction} (h : 0 < f.den) :
    ‖Series.val (normalized N f)‖ ≤ 1 := by
  have hr : 1 ≤ growthR N := by unfold growthR; exact one_le_pow₀ (by norm_num)
  rw [pointEq N h,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (meshPos _ _),
    div_le_iff₀ (meshPos _ _),one_mul,← dist_eq_norm]
  exact Line.displacement (Line.scaleBounds _).1 hr _

open Polynomial
open Nodal (orders)
theorem seriesEq {B R : ℝ} (hm : 0 < mesh B R) (a z:ℂ) (u:Fixed.Samples) :
    (Lagrange.interpolate univ (Nodal.nodes B R a) u).eval z =
      ∑ k ∈ range orders, Fixed.component u k * ((z-a)/(mesh B R:ℂ))^k := by
  let f := Nodal.nodes B R a
  let m := (mesh B R : ℂ)
  have hn : m ≠ 0 := by unfold m; exact_mod_cast hm.ne'
  have hi : Function.Injective f := by
    intro i j h
    exact Nodal.distinct (mul_left_cancel₀ hn (add_left_cancel h))
  let t := (z-a)/m
  let P := fun y : Fixed.Samples => Lagrange.interpolate univ f y
  let T := fun y => (P y).comp (C a + C m * Polynomial.X)
  have hd (y) : (T y).natDegree < orders := by
    have hh : (P y).natDegree < orders := by
      by_cases h : P y = 0
      · rw [h,natDegree_zero]; exact Fixed.sizePos
      apply (natDegree_lt_iff_degree_lt h).mpr
      simpa [P] using Lagrange.degree_interpolate_lt y (s:=univ) hi.injOn
    have hc : (C a + C m * Polynomial.X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    unfold T
    rw [natDegree_comp]
    exact lt_of_le_of_lt ((Nat.mul_le_mul_left _ hc).trans_eq (mul_one _)) hh
  have hc (y) (k : ℕ) (hk : k < orders) : (T y).coeff k = Fixed.component y k := by
    have hh : (fun i => (T y).eval (Nodal.fixed i)) = y := by
      funext i
      simp only [T,eval_comp,eval_add,eval_mul,eval_C,eval_X]
      exact Lagrange.eval_interpolate_at_node y hi.injOn (mem_univ i)
    rw [← Fixed.componentPoly _ (hd y) hk,hh]
  have he (y) : (T y).eval t = (P y).eval z := by
    simp only [T,eval_comp,eval_add,eval_mul,eval_C,eval_X,t,mul_div_cancel₀ _ hn,
      show a + (z - a) = z by ring]
  change (P u).eval z = _
  rw [← he,eval_eq_sum_range' (hd u)]
  exact sum_congr rfl fun i hi => by rw [hc _ _ (mem_range.mp hi)]

end Rectangles.Analysis.Digits.Fast.Interp
