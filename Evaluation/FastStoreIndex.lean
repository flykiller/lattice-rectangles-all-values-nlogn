import FastStorePlan
import FastLevelIndex

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N i j k : ℕ} 

namespace Cells.World
open Line Line.Fixed RegularCount Tensor
variable {α β γ : Type} {d : Codec α} {e : Codec β} {v : α} {u : β}
variable {L R B C : ℕ}

namespace BSize
open Codec Cells.Calc
open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits
  regDigitsAt fieldDigitsAt
open Level
variable {f : ℕ → ℕ}

theorem locals (h : LogWidth f) : LogWidth (fun N ↦ Transfer.localSize N (f N)) :=
  (((LogWidth.fixed 512).mul (LogWidth.radius.pow 2)).add h).ofBound
    (fun _ _ ↦ max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

theorem slotCount (h : LogWidth f) : LogWidth (fun N ↦ Level.slots N (f N)) :=
  ((LogWidth.fixed 16).mul LogWidth.root).mul (locals h)

theorem planSize : LogWidth (fun N ↦ planCost (maxField N)) := by
  have ht := (Linear.bit.mul 152).power
  exact (LogWidth.fixed 100).mul (((LogWidth.fixed 1).add ht).add (ht.mul ht))

theorem index (h : LogWidth f) (g : ℕ → ℕ) :
    Family Codec.indexes (fun N ↦ Level.index N (f N) (g N)
      (Direction.store N Direction.table)) := by
  have hh : LogWidth (fun N ↦ N.sqrt/f N) :=
    LogWidth.root.ofBound (fun _ _ ↦ Nat.div_le_self _ _)
  refine ⟨_,cost hh (cost (slotCount h) planSize),fun N hn ↦ ?_⟩
  unfold Codec.indexes Codec.plane Level.index
  apply tabulate
  intro i
  dsimp only
  apply tabulate
  intro j
  exact planFit hn (entrySize hn _ _ i j)

theorem indices (w p : Bool) :
    Family Codec.indices (fun N ↦ (queryTree w p N).plans) := by
  have h := index (levelWidth 4 (by decide)) (fun _ ↦ 0)
  have m := index (levelWidth 3 (by decide)) (fun N ↦ Level.width N 4)
  have l := index (levelWidth 2 (by decide)) (fun N ↦ Level.width N 3)
  simp only [queryTree,LeafPath.computedTree,Level.make]
  exact h.pair (m.pair l)

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
