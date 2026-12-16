import FastReapFive

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 112000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Reap
open Ledger Ledger.Strand Safe
open Finset Rectangles.Sieve Rectangles.FastSieve Brush
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Answers
variable {I J : α → ℕ}

def atIndex (N i : ℕ) := Rectangles.assemble (Prefix.xVal N) (Prefix.yVal N) (i+1)
def array (N : ℕ) := Bins.row N (atIndex N)
def tape := Bins.code.via array
noncomputable def solved := Prefix.solved.both tape

theorem read (hi : i < N) : (array N).getD i 0 = atIndex N i := by
  simp only [array,Bins.row,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hi,
    Option.getD_some]

theorem same (hi : i < N) :
    atIndex N i = (Rectangles.FastSieve.recover N (Brush.estimates N)).data.getD i 0 :=
  ((streamSpec N N (Prefix.xVal N) (Prefix.yVal N)).2.2.2 i hi).symm

theorem signal (hn : 2^32 ≤ N) (hi : i < N) :
    atIndex N i = (Signal.run N).getD i 0 := by
  rw [Brush.same hn,same hi]

theorem correct (hn : 2^32 ≤ N) (hi : i < N) :
    atIndex N i = ((Rectangles.Geometry.rectangles (i+1)).card : ℤ) :=
  (signal hn hi).trans ((Signal.complete N).2 i hi)

theorem eq (hn : 2^32 ≤ N) : array N = Signal.run N := by
  have hh : (array N).size = N := Array.size_ofFn
  have hv := (Signal.complete N).1
  apply Array.ext (hh.trans hv.symm)
  intro i hi hu
  have he := (read (hi.trans_eq hh)).trans (signal hn (hi.trans_eq hh))
  simpa only [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hi,
    Array.getElem?_eq_getElem hu,Option.getD_some] using he

theorem bits (hn : 2^32 ≤ N) (hi : i < N) :
    |atIndex N i| < 2^(8*precision N+6) := by
  have he := outputBound (Prefix.small hn hi.le) hi.le (Nat.succ_pos i) hi
  exact he.2.2.2.2.2.2.2

end Answers
end Reap
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
