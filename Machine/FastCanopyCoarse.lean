import FastCanopyPlane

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
namespace Coarse
open Panel
variable {g : ℕ} {I J R L' : α → ℕ}

def source (N g : ℕ) := Panel.build N (terms g) (Cook.panelBits g N)
def result (g : ℕ) := Panel.chart.via (fun N ↦ source N g)

theorem matchBuild (N g : ℕ) :
    source N g = Panel.write N (coarse N) (terms g) (value N g) := rfl

theorem measureResult (g : ℕ) : Measured (result g) :=
  Plane.measure coarse (terms g) (fun N ↦ value N g)

theorem roomResult (g : ℕ) : Tapes.LinearSpace (result g) :=
  Plane.room Plane.coarse (terms g) (fun N ↦ value N g)

theorem finish (h : Cook.Inputs W) (a : Tapes.Present W (table g)) :
    Issued.Total W (result g) := by
  refine Plane.write (f:=fun N ↦ value N g) (r:=terms g) Plane.coarse (dimension h) (arcDimension h) ?_
  intro β U q i j k v hi hj hk hu hv hw b
  have he := read (h.extend v) (a.extend v) hi hj hk hu hv hw b
  exact ⟨scalar he.re,scalar he.im⟩

noncomputable def solved := (Ledger.complete.both (table Signal.accuracy)).both (result Signal.accuracy)

theorem tableRecipe :
    Arena.Recipe (Ledger.complete.both (table Signal.accuracy)) := by
  refine Issued.chain Ledger.assembled (tableMeasure _) (tableSpace _) ?_
  intro α W h a
  exact tableTotal h (Cook.loaded (Ledger.unpack h a).2.1).1

theorem recipe : Arena.Recipe solved :=
  Issued.chain tableRecipe (measureResult _) (roomResult _) (fun h a ↦ finish h a.split.2)

end Coarse
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
