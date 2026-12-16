import FastSliceCore
import FastFieldCore
import FastRegQuery
import FastLevelPeak
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s m b k d D u j : ℕ} {w p : Bool}


open Series (Counted)
open Finset

theorem rowCount (T : Leaf) (n d : ℕ) : (takeRow T n d).reads = 4*(d+1) := by
  unfold takeRow
  generalize d+1 = m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [tabulate]
    change (tabulate (pairAt T n d) m).reads + 4 = _
    omega


theorem sliceCount (T : Leaf) (n t : ℕ) :
    (slice T n t).reads = 1+2*t*(t+1) := by
  have hh : (tabulate (takeRow T n) t).reads = 2*t*(t+1) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [tabulate]
      dsimp only
      rw [ih,rowCount]
      ring
  exact congrArg (1 + ·) hh


end Rectangles.Analysis.Digits.Fast.Level
