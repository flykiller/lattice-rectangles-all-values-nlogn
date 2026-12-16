import FastCanopyColumn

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
namespace Totals
open Line.ZTransform (shrink)
variable {g : ℕ} {S : α → ℕ}

def output (g : ℕ) := Arena.column (sample g)

theorem sampleSize (N g : ℕ) : (sample g N).size = grid N :=
  (Signal.follows N g _ (grid N)).2.2.2

theorem measureOutput (g : ℕ) : Measured (output g) := Measured.via vectorMeasure _

theorem spaceOutput (g : ℕ) : Tapes.LinearSpace (output g) := by
  refine ⟨13,fun N hn ↦ ?_⟩
  rw [output,Arena.columnLength,sampleSize]
  have := (gridBounds N (by omega)).2.1
  omega

theorem run (h : Cook.Inputs W) (a : Tapes.Present W (table g)) :
    Issued W (fun x ↦ (output g).pack (W.N x)) (fun x ↦ 4*grid (W.N x)+1) := by
  refine Column.write (A:=fun x ↦ sample g (W.N x)) h.modulus (fun _ ↦ sampleSize ..) ?_
  intro β U q i v hi hl
  have he := read (h.extend v) (a.extend v) hi (fun y ↦ by rw [v.size];exact hl y)
  rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at he
  exact he

theorem finish (h : Cook.Inputs W) (a : Tapes.Present W (table g)) :
    Issued.Total W (output g) := by
  refine Issued.total (run h a) 17 ?_
  intro x hn
  have := (gridBounds (W.N x) (by omega)).2.1
  have := Nat.le_mul_of_pos_right (W.N x) (precisionPos (W.N x))
  omega

theorem assembled : Arena.Recipe (solved.both (output Signal.accuracy)) :=
  Issued.chain recipe (measureOutput _) (spaceOutput _) (fun h a ↦ finish h a.split.2)

end Totals
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
