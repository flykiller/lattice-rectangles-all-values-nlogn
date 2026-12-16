import FastExactTerms
import FastArenaCases

namespace Rectangles.Analysis.Digits.Fast.Exact
open Line Line.Fixed Safe Finset Far Line.ZTransform
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

open RegularCount CyclicRow.Ram.Flow.Cells CyclicRow.Ram.Flow.Cells.Setup
open CyclicRow.Ram.Flow.Cells.World CyclicRow.Ram.Flow.Cells.Setup.SeriesWork

theorem fromFits {v : VecZ} (h : Fixed.fits k v) (hk : k ≤ d) : Bounded d v :=
  ⟨CyclicRow.Width.Small.up (e := k-1) h.1.le (by omega),
    CyclicRow.Width.Small.up (e := k-1) h.2.le (by omega)⟩

theorem boundedColumn {A : ℕ → Array VecZ} {L : ℕ → ℕ} (hL : BSize.Linear L)
    (hs : ∀ N, 2^32 ≤ N → (A N).size ≤ k*N)
    (hw : ∀ N, 2^32 ≤ N → ∀ i < (A N).size, Bounded (L N) (load (A N) i)) :
    BSize.Family (Codec.vec.array 0) A := by
  refine ⟨_,BSize.cost ((LogWidth.fixed k).mul BSize.identity)
    (hL.power.add (LogWidth.fixed 2)),?_⟩
  intro N hn
  exact Enclosed.arrayD (d := Codec.vec) 0 (fun i hi => BSize.vecWord (hw N hn i hi)) (hs N hn)

def samples (N : ℕ) := (input N).samples

theorem sampleSize (hn : 2^32 ≤ N) : (samples N).size = grid N := (inputOK hn).size

theorem samplesWidth (hn : 2^32 ≤ N) (hi : i < grid N) :
    Bounded (54*precision N+606) (load (samples N) i) :=
  fromFits ((inverseWidth hn).2.2.2.2.1 i hi) (inverseWidth hn).1

theorem sampleStorage (N : ℕ) (hn : 2^32 ≤ N) : (samples N).size ≤ 4*N :=
  (sampleSize hn).trans_le (gridBounds _ (by omega)).2.1

theorem sampleColumn : BSize.Family (Codec.vec.array 0) samples :=
  boundedColumn ((BSize.Linear.bit.mul 54).add (BSize.Linear.fixed 606)) sampleStorage
    (fun _ hn _ hi => samplesWidth hn (hi.trans_eq (sampleSize hn)))

theorem sampleLayout : Tapes.Bound (Arena.column samples) :=
  Arena.columnBound sampleColumn sampleStorage

end Rectangles.Analysis.Digits.Fast.Exact
