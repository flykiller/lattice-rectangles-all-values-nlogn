import FastPrepTapeTransfer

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

noncomputable def tree (w p : Bool) :=
  Tallies.atlas.both ((Lift.result w p).both (leaves w))

theorem leafEq (w p : Bool) (N : ℕ) :
    (queryTree w p N).tails = LeafBank.material N w := by
  simp only [queryTree,LeafPath.computedTree,Level.make]

theorem treeEq (w p : Bool) (N : ℕ) :
    ((tree w p).pack N) = Codec.tree.pack (queryTree w p N) := by
  change _ = World.join
    (World.join (Codec.boxes.pack (queryTree w p N).boxes)
      (Codec.indices.pack (queryTree w p N).plans))
    (World.join (Codec.layers.pack (queryTree w p N).layers)
      (Codec.cache.pack (queryTree w p N).tails))
  rw [Node.boxesEq,Tallies.chartEq,Lift.layersEq,leafEq]
  rfl

theorem treeBound (w p : Bool) : Tapes.Bound (Codec.tree.via (queryTree w p)) :=
  (Tallies.atlasBound.both ((Lift.resultBound w p).both (leavesBound w))).transfer
    (treeEq w p)

theorem Prepared.copyAtlas (h : Prepared W) : Makes W Tallies.atlas :=
  Present.copy h.tree.split.1 Tallies.atlasBound (Tapes.Bound.positive _ _)

theorem Prepared.copyLeaves (h : Prepared W) (w : Bool) : Makes W (leaves w) :=
  Present.copy (h.cache.mode w) (leavesBound w) (fun _ ↦ Nat.succ_pos _)

theorem Prepared.treeMake (h : Prepared W) (w p : Bool) :
    Makes W (Codec.tree.via (queryTree w p)) := by
  have t : Makes W (tree w p) :=
    h.copyAtlas.both Tallies.atlasBound.measured
      ((h.layerMake w p).both (Lift.resultBound w p).measured (h.copyLeaves w))
  exact t.transfer (treeEq w p)

theorem modeBound (w p : Bool) : Tapes.Bound (Directory.byMode w p) :=
  (Tallies.modeBound w p).both (treeBound w p)

theorem Prepared.mode (h : Prepared W) (w p : Bool) : Makes W (Directory.byMode w p) :=
  (h.modeMake w p).both (Tallies.modeBound w p).measured (h.treeMake w p)

end Assembly
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
