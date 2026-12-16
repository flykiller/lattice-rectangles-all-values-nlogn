import FastStoreMoments
import FastInterpScan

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
variable {d' : ℕ}

theorem stack (hd : d' = 1 ∨ d' = 2) (p : Bool) :
    Family Codec.stack (fun N ↦ CyclicRow.cube orders N d' rfl p) := by
  have ha := LogWidth.bitCount.add (LogWidth.fixed 1)
  have hr := ((LogWidth.fixed 514).mul LogWidth.radius).add (LogWidth.fixed 1)
  have hw := Linear.bit.mul WidthProof.factor
  have hv := cost (LogWidth.fixed orders) (hw.power.add (LogWidth.fixed 2))
  refine ⟨_,cost ha (cost hr (cost hr (cost (LogWidth.root.add (LogWidth.fixed 1)) hv))),?_⟩
  intro N hn
  unfold Codec.stack CyclicRow.cube
  apply tabulate
  intro a
  apply tabulate
  intro i
  apply tabulate
  intro j
  apply Enclosed.arrayD (d := Codec.column)
    (a := CyclicRow.column orders N a i j d' rfl p) 0
  · intro k hk
    rw [CyclicRow.column,(Build.fillSpec ..).1,scanSize] at hk
    apply vecColumn
    intro t
    have ha' : a.val ≤ precision N := Nat.le_of_lt_succ a.isLt
    have h := (Width.columnFits rfl ha' (Nat.le_of_lt_succ i.isLt)
      (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ hk) hd p t).1
    exact Width.vector h (WidthProof.sizes hn).row
  · rw [CyclicRow.column,(Build.fillSpec ..).1,scanSize]

theorem series (hd : d' = 1 ∨ d' = 2) :
    Family Codec.series (fun N ↦ CyclicRow.build N d') := by
  have h : (fun N ↦ CyclicRow.build N d') =
      (fun N ↦ CyclicRow.tables orders N d' rfl) := by
    funext N
    rw [CyclicRow.buildEq N hd,CyclicRow.tablesEq N hd]
  rw [h]
  exact (stack hd false).pair (stack hd true)

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
