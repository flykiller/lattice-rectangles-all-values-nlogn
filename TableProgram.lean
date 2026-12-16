import FiniteTable
import FastSignalResult

/- The executable source of the table algorithm. Small inputs and all
   constants of the compiled finite branch use the same integer formula. -/
namespace Rectangles.TableProgram
open Analysis.Digits.Fast

def run (N : Nat) : Array Int :=
  if 2^32 ≤ N then Signal.large N else FiniteTable.compute N

theorem finite (N : Nat) : FiniteTable.compute N = Signal.direct N :=
  FiniteTable.computeEq N

theorem same (N : Nat) : run N = Signal.run N := by
  rw [run, Signal.run, finite]

theorem correct (N : Nat) : Signal.Correct N (run N) := by
  rw [same]
  exact Signal.complete N

theorem literal {i L : Nat} (hi : i < L) :
    (FiniteTable.compute L).getD i 0 = (Geometry.rectangles (i+1)).card := by
  rw [finite]
  exact (Signal.directCorrect L).2 i hi

theorem take {i N L : Nat} (h : N ≤ L) (hi : i < N) :
    (FiniteTable.compute L).getD i 0 = (run N).getD i 0 := by
  rw [literal (Nat.lt_of_lt_of_le hi h), (correct N).2 i hi]

end Rectangles.TableProgram
