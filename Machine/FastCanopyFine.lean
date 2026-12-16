import FastCanopyMove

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
namespace Canopy
open Ledger Ledger.Strand Safe
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Fine
open Panel
variable {g : ℕ} {I J R : α → ℕ}

def source (N g : ℕ) := Panel.layer N g (Panel.storedBits N g)
def result (g : ℕ) := Panel.chart.via (fun N ↦ source N g)

theorem matchLayer (N g : ℕ) :
    source N g = Panel.write N (fine N) (shorter g) (value N g) := rfl

theorem measure (g : ℕ) : Measured (result g) :=
  Plane.measure fine (shorter g) (fun N ↦ value N g)

theorem room (g : ℕ) : Tapes.LinearSpace (result g) :=
  Plane.room Plane.fine (shorter g) (fun N ↦ value N g)

theorem dimension (h : Cook.Inputs W) : Num W.env (fun x ↦ Panel.side (W.N x) (fine (W.N x))) :=
  (((Num.const 2).mul h.root).div h.fineStride).add (Num.const 1)

theorem arcDimension (h : Cook.Inputs W) : Num W.env (fun x ↦ Panel.cols (W.N x) (fine (W.N x))) :=
  (((Num.const 2).mul h.offset).div h.fineArc).add (Num.const 1)

theorem finish (h : Cook.Inputs W) (a : Tapes.Present W (Coarse.result g)) :
    Issued.Total W (result g) := by
  refine Plane.write (f:=fun N ↦ value N g) (r:=shorter g) Plane.fine (dimension h) (arcDimension h) ?_
  intro β U q i j k v hi hj hk _ _ hw b
  exact choose (h.extend v) (a.extend v) hi hj hk hw b

noncomputable def solved := Coarse.solved.both (result Signal.accuracy)

theorem recipe : Arena.Recipe solved :=
  Issued.chain Coarse.recipe (measure _) (room _) (fun h a ↦ finish h a.split.2)

end Fine
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
