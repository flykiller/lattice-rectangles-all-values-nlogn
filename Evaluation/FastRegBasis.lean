import FastSingleInterval
namespace Rectangles.Analysis.Digits.Fast.Regular
open Line Line.Fixed Safe Far Level Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k : ℕ} {w p : Bool}

open Polynomial

-- The regular interpolation uses the same fixed circle as the two tails.
noncomputable def coeff (N : ℕ) (w : Bool) (k : ℕ) :=
  Fixed.component (Nodal.regularValues w (growthR N)) k * ((16:ℂ)*Short.radius N)^k

theorem regularEq (N : ℕ) (w : Bool) :
    Nodal.regular w (growthR N) =
      ∑ k ∈ range orders, C (coeff N w k) * Polynomial.X^k := by
  have hr : 0 < (Short.radius N:ℝ) := by unfold Short.radius; positivity
  have he : (Short.radius N:ℝ) = growthR N := radEq N
  have hm : 0 < mesh 8 (growthR N) := by rw [← he,mesh]; positivity
  have hg : (mesh 8 (growthR N):ℂ) = ((16:ℂ)*Short.radius N)⁻¹ := by
    rw [← he,mesh]
    push_cast
    rw [div_eq_mul_inv,mul_inv,mul_inv]
    ring
  apply Polynomial.funext
  intro z
  rw [Nodal.regular,Interp.seriesEq hm,eval_finsetSum,sub_zero,hg]
  exact sum_congr rfl fun k _ => by
    rw [eval_mul,eval_C,eval_pow,eval_X,div_inv_eq_mul,mul_pow,coeff]
    ring

noncomputable def momentSum (d : ℕ) (v : Array ℕ) (P : ℂ[X]) :=
  ∑ j ∈ range (d+1), P.coeff j * (v.getD j 0:ℂ)

theorem momentAdd (d : ℕ) (v : Array ℕ) (P Q : ℂ[X]) :
    momentSum d v (P+Q) = momentSum d v P + momentSum d v Q := by
  simp only [momentSum,coeff_add,add_mul,sum_add_distrib]

theorem momentScale (d : ℕ) (v : Array ℕ) (x : ℂ) (P : ℂ[X]) :
    momentSum d v (C x * P) = x*momentSum d v P := by
  simp only [momentSum,coeff_C_mul,mul_sum,mul_assoc]

theorem momentLinear (v : Array ℕ) (x y : ℂ) (hi : i < n) :
    momentSum n v (Nodal.lin x y * Polynomial.X^i) =
      x*(v.getD i 0:ℂ) + y*(v.getD (i+1) 0:ℂ) := by
  have mono (j : ℕ) (hj : j ≤ n) : momentSum n v (Polynomial.X^j) = (v.getD j 0:ℂ) := by
    rw [momentSum,sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    · simp
    · intro l _ hl
      simp [coeff_X_pow,hl]
  rw [Nodal.lin,add_mul,momentAdd,momentScale,mono i hi.le,mul_assoc,← pow_succ',
    momentScale,mono _ hi]

theorem momentSeries (n : ℕ) (v : Array ℕ) (d : ℕ) (g : ℕ → ℂ[X]) :
    momentSum n v (∑ j ∈ range d, g j) = ∑ j ∈ range d, momentSum n v (g j) := by
  induction d with
  | zero => simp [momentSum]
  | succ d ih => rw [sum_range_succ,momentAdd,ih,sum_range_succ]

end Rectangles.Analysis.Digits.Fast.Regular
