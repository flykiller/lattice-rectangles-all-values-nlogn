import FastStoreVec
import FastSeedBound
import FastSampleBound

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
variable {b : ℕ → ℕ}

theorem roots (h : Linear b) : Record (rootsAt b) :=
  record (columns ((h.mul 2).add (Linear.fixed 4)) (fun N _ i ↦ rootsWidth orders (b N) i))

theorem piVal (h : Linear b) : Record (piAt b) :=
  record (singleVec ((h.mul 3).add (Linear.fixed 21)) (fun N _ ↦ piWidth (b N)))

theorem basisVals (h : Linear b) : Record (basisAt b) :=
  (roots h).both (piVal ((h.add (Linear.fixed (extra (2*4+1+1)))).add
    (Linear.fixed (extra (2+4+1)))))

theorem samples (w : Bool) : Record (Codec.column.via (fun n ↦ nodeSamples orders n w)) := by
  apply record
  apply columns (Linear.bit.mul (14+2*orders+Nat.clog 2 orders))
  intro N _ i
  rw [nodeSamples]
  exact sampleLinear (n := orders) (by decide) N i.val w

theorem centerSize : LogWidth sizeAt :=
  ((LogWidth.fixed 9).mul LogWidth.denominatorSize).mul LogWidth.denominatorSize

theorem centers (h : Linear b) : Record (centerAt b) := by
  have t := Linear.extraOf ((centerSize.add centerSize).add (LogWidth.fixed 1))
  have u := Linear.extraOf ((centerSize.add (LogWidth.fixed 1)).add (LogWidth.fixed 1))
  exact (t.unit.both u.unit).both (piVal (((((h.add (Linear.fixed 2)).add t).add u).add
    (Linear.fixed (extra 2))).add (Linear.fixed (extra (2+4+1)))))

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
