import FastRegQuery
import FastRegBuild
namespace Rectangles.Analysis.Digits.Fast.Regular
open Line Line.Fixed Safe Far Level Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k : ℕ} {w p : Bool}



theorem phaseValid (N s a i : ℕ) (w : Bool) (u : ℤ) :
    Ball.Valid a (phaseZ N s i u (model N a w)) (Nodal.phaseAt N (Line.angle N s) i u) := by
  have hm : 0 < denominator N := by unfold denominator; positivity
  have he := Series.rawPhaseEq N s hm i u
  rw [Int.cast_natCast] at he
  rw [show Line.angle N s = (s:ℝ)/denominator N from rfl,he]
  have h := (scaleValid N a w).product
    (Interp.exactValid a 0 (Series.rawPhase N s (denominator N) i u))
  rw [Center.scaleCast,pow_zero,div_one] at h
  exact h


noncomputable def target (N s : ℕ) (w p : Bool) (r : Row) (v : Array ℕ) :=
  polyResult N w (Nodal.α N (Line.angle N s) r) (Nodal.β N (Line.angle N s) r)
    (wt N p r.start) (Line.slope N p r) v

theorem polyValid (N s a : ℕ) (w p : Bool) (r : Row) (v : Array ℕ) :
    Ball.Valid a (evaluate orders N s p r v (model N a w)) (target N s w p r v) := by
  rw [target,polyEq]
  unfold evaluate series
  apply sumValid
  intro j hj
  have hu : Ball.Valid a (Interp.weight N p r.start) (wt N p r.start) := by
    simpa [Line.index] using Interp.weightValid a N p r 0
  exact (readValid N a w hj).product (innerValid v j (phaseValid N s a _ w _)
    (phaseValid N s a _ w _) hu (Interp.slopeValid a N p r))

end Rectangles.Analysis.Digits.Fast.Regular
