import FastReapRun
import SieveMoments

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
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
namespace Prefix
variable {I J : α → ℕ}

def xVal (N : ℕ) := xTable N (Brush.estimates N)
def yVal (N : ℕ) := yTable N (Brush.estimates N)
def data (N i : ℕ) := Rectangles.scan (xVal N) (yVal N) i

theorem xEq (hn : 2^32 ≤ N) (hi : 0 < i) (hu : i ≤ N) :
    xVal N i = Rectangles.X (Rectangles.primitive N false) i := by
  unfold xVal xTable Rectangles.X
  rw [(columnPrimitive (Brush.ready hn) false).2 _ hi hu]

theorem yEq (hn : 2^32 ≤ N) (hi : 0 < i) (hu : i ≤ N) :
    yVal N i = Rectangles.Y (Rectangles.primitive N true) i := by
  unfold yVal yTable Rectangles.Y
  rw [(columnPrimitive (Brush.ready hn) true).2 _ hi hu]

theorem xRead (h : Cook.Inputs W) (u : Tapes.Present W Pass.solved) (hi : Num W.env I)
    (hl : ∀ x, 0 < I x) (hu : ∀ x, I x ≤ W.N x) :
    Z W.env (fun x ↦ xVal (W.N x) (I x)) := by
  have hh := Pass.read h u false hi hl hu
  have ht := (hi.sub (Num.const 1)).div (Num.const 2)
  exact (((Z.const 4).mul hh).add ((Z.const 2).mul ht.val)).eq
    (fun x ↦ (xEq (h.large x) (hl x) (hu x)).symm)

theorem yRead (h : Cook.Inputs W) (u : Tapes.Present W Pass.solved) (hi : Num W.env I)
    (hl : ∀ x, 0 < I x) (hu : ∀ x, I x ≤ W.N x) :
    Z W.env (fun x ↦ yVal (W.N x) (I x)) :=
  ((Z.const 4).mul (Pass.read h u true hi hl hu)).eq
    (fun x ↦ (yEq (h.large x) (hl x) (hu x)).symm)

theorem small (hn : 2^32 ≤ N) (hi : i ≤ N) : smallState N i (data N i) := by
  have hh := momentBound (weightsBound (Brush.ready hn)) hi
  rwa [(streamSpec ..).1] at hh

end Prefix
end Reap
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
