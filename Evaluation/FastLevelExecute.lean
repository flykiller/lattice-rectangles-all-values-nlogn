import FastPoleTables
import FastRowCode
import FastLevelJobs
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
open Series (Counted)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s b k d j : ℕ} {w p : Bool}

def rowCap (d : ℕ) := 34+(d+1)*2

theorem executeCost (N s d : ℕ) (p : Bool) (T : RowTables) (z : Job) :
    (execute N s d p T z).reads ≤ rowCap d := by
  cases z with
  | empty | one => exact Nat.zero_le _
  | row r => exact getRowCost N s (denominator N) r p d T

noncomputable def target (N s : ℕ) (w p : Bool) :=
  ideal (Nodal.targetRow N (Line.angle N s) w p) (Nodal.arrayRow N (Line.angle N s) w p)

noncomputable def evaluated (N s b : ℕ) (w p : Bool) : RowOutput → ℂ
  | .empty => 0
  | .one i => Nodal.targetRow N (Line.angle N s) w p i
  | .row r v => rowResult N (Line.angle N s) r w p b v

noncomputable def rowTol (b : ℕ) := 24*stepSize b
theorem tolPos (b : ℕ) : 0 ≤ rowTol b := by unfold rowTol stepSize; positivity

theorem executeError (hn : 2 ≤ N) (s b : ℕ) (w p : Bool) (z : Job) (hz : proper z) :
    ‖evaluated N s b w p (execute N s Nodal.orders p (standardRows N (denominator N) b) z).data -
      target N s w p z‖ ≤ rowTol b := by
  cases z with
  | empty | one => simpa only [execute,evaluated,target,ideal,sub_self,norm_zero] using tolPos b
  | row r =>
    have hp : 0 < denominator N := by unfold denominator; positivity
    have hh := rowAccuracy hn s hp r hz.1 hz.2 w p b
    rw [show ((s:ℤ):ℝ)/denominator N = Line.angle N s by rw [Int.cast_natCast]; rfl] at hh
    exact hh

end Rectangles.Analysis.Digits.Fast.Level
