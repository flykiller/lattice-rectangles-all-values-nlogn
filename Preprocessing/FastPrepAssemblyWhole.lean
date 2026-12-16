import FastPrepAssemblyTree

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}

set_option maxHeartbeats 188000
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits
  regDigitsAt fieldDigitsAt

namespace Assembly
open Cells.Setup.Frame Tapes
open Nodal (orders)
attribute [local irreducible] LeafBank.material LeafBank.values Level.stage
variable {w' p' : Bool}

noncomputable def points := Codec.points.via Radial.points

theorem measurePoints : Frame.Measured Codec.points :=
  Frame.Measured.via (Frame.Measured.pair
    (Frame.Measured.array FixedWidth.vec.measured 0) Codec.vecList)
    (fun v : Single.Bank ↦ (v.magnitudes,v.rotations))

theorem pointsBound : Tapes.Bound points := by
  refine ⟨measurePoints.via _,BSize.points,16,fun N hn ↦ ?_⟩
  have ht := Points.space hn
  change (Codec.points.pack (Radial.points N)).length ≤ _
  omega

theorem commonBound : Tapes.Bound Directory.common :=
  Tallies.initialBound.both (pointsBound.both Tallies.rowBound)

theorem Prepared.common (h : Prepared W) : Makes W Directory.common := by
  have a : Makes W points := Makes.ofNext (Points.pointWriter h.input h.root).emit
  have b : Makes W Tallies.rows :=
    Present.copy h.rows.split.1 Tallies.rowBound (fun _ ↦ Nat.succ_pos _)
  exact h.initialMake.both Tallies.initialBound.measured (a.both pointsBound.measured b)

theorem directoryBound : Tapes.Bound Directory.layout :=
  commonBound.both (Tapes.Bound.modes (fun w ↦ Tapes.Bound.modes (modeBound w)))

theorem Prepared.directory (h : Prepared W) : Makes W Directory.layout :=
  h.common.both commonBound.measured (Makes.modes
    (fun w ↦ Tapes.Bound.modes (modeBound w))
    (fun w ↦ Makes.modes (modeBound w) (h.mode w)))

noncomputable def whole := prep.both Directory.layout

theorem wholeBound : Tapes.Bound whole := prepBound.both directoryBound

theorem wholeMake (g : Cubes.Grid W) : Makes W whole := by
  apply Makes.onLarge
  have a : Extends (big W) W Subtype.val := ⟨fun _ ↦ rfl,fun x ↦ x⟩
  apply (prepMake (g.extend a)).join prepBound.measured
  intro β U q v s
  exact (prepRead (g.extend (v.trans a)) (fun y ↦ by rw [v.size]; exact (q y).property) s).directory

end Assembly
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
