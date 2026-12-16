import FastStorePoints
import FastAdaptiveData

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

theorem scalarNat (h : i ≤ B) : Enclosed (B+1) (Codec.unsigned.pack i) :=
  Enclosed.single (by rw [Int.natAbs_natCast]; omega) (Nat.succ_pos _)

theorem tabulate {f : Fin k → α} (z : α) (h : ∀ i, Enclosed B (d.pack (f i))) :
    Enclosed (Enclosed.cost k B) ((d.array z).pack (Array.ofFn f)) :=
  Enclosed.tab (d := d) h le_rfl

theorem powers (n : ℕ) : Family Codec.pillars (fun N ↦ makePowers N n) := by
  have ha := LogWidth.root.add (LogWidth.fixed 1)
  have ht := ha.mul (Linear.bit.power.pow n)
  refine ⟨_,cost (LogWidth.fixed (n+1)) (cost (ha.add (LogWidth.fixed 1))
    (ht.add (LogWidth.fixed 1))),?_⟩
  intro N _
  unfold Codec.pillars makePowers
  apply tabulate
  intro j
  apply Enclosed.arrayD (d := Codec.unsigned) (a := powerRow j.val (N.sqrt+1)) 0
  · intro i _
    exact scalarNat (scanBound (sqrtFits (N := N) le_rfl) (Nat.le_of_lt_succ j.isLt)
      le_rfl i)
  · rw [powerRow,scanSize]

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
