import FastCatalogArithmetic
import FastFieldCore
import FastRegRow
namespace Rectangles.Analysis.Digits.Fast.Parts
open Line Line.Fixed Safe Far Level Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k : ℕ} {w p : Bool}



theorem sumQEq (f : ℕ → Fraction) (k : ℕ) :
    Series.val (sumQ f k) = ∑ i ∈ range k, Series.val (f i) := by
  induction k with
  | zero => simp [sumQ,integerEq]
  | succ k ih => rw [sumQ,plusEq,ih,sum_range_succ]


theorem rateEq (N s : ℕ) :
    Series.val (rate N s) = Nodal.phaseRate N (Line.angle N s) := by
  have hp := Real.pi_pos
  have hg : (0:ℝ) < grid N := by exact_mod_cast (gridAll N).1
  have he : denominator N = grid N := rfl
  apply Complex.ext <;>
    simp only [rate,Series.val,Nodal.phaseRate,Nodal.angle,Line.angle,he,Safe.depth,precision] <;>
    push_cast <;> field_simp
  ring



theorem axisAEq (N s l : ℕ) :
    Series.val (axisA N s l) = Nodal.leafA N (Line.angle N s) l := by
  have hm : 0 < denominator N := by unfold denominator; positivity
  rw [axisA,minusEq,timesQEq,rateEq,integerEq,integerEq,nearestEq _ _ (by positivity)]
  simp only [Nodal.leafA,Line.tag,Nodal.angle,Line.angle,show denominator N = grid N from rfl,
    Int.cast_natCast,Int.cast_mul,div_mul_eq_mul_div]

theorem axisBEq (N s : ℕ) :
    Series.val (axisB N s) = Nodal.leafB N (Line.angle N s) := by
  have hm : 0 < denominator N := by unfold denominator; positivity
  rw [axisB,timesQEq,minusEq,rateEq,integerEq,integerEq,nearestEq _ _ (by positivity)]
  simp only [Nodal.leafB,Nodal.angle,Line.angle,show denominator N = grid N from rfl,
    Int.cast_natCast,show Short.width N = leafM N from rfl]

end Rectangles.Analysis.Digits.Fast.Parts
