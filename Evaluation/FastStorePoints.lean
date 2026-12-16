import FastStoreSamples
import FastRadialRead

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
variable {b c : ℕ → ℕ} {a : ℕ → Array VecZ}

theorem shared : Record Codec.commonFields := by
  obtain ⟨hl,hw,hv⟩ := scaleFields
  have hr := (digits false false).1
  exact ((rowScale.unit.both hl.unit).both (hw.unit.both hv.unit)).both
    (point.both ((roots hr).both (centers hr)))

theorem perMode (w p : Bool) : Record (Codec.varying w p) := by
  obtain ⟨_,hr,hf⟩ := digits w p
  exact (((shifts w p).both (samples w)).both (basisVals hr)).both
    ((basisVals hf).both (centers hf))

theorem vecListBound (hb : Linear b) (hc : LogWidth c)
    (hs : ∀ N, 2^32 ≤ N → (a N).size = c N)
    (hv : ∀ N, 2^32 ≤ N → ∀ i < c N, Bounded (b N) ((a N).getD i 0)) :
    Family Codec.vecList a := by
  refine ⟨_,cost hc (hb.power.add (LogWidth.fixed 2)),fun N hn ↦ ?_⟩
  apply Enclosed.arrayD (a := a N) (d := Codec.vec) 0 _ (hs N hn).le
  intro i hi
  rw [hs N hn] at hi
  exact vecWord (hv N hn i hi)

theorem magBound : Family Codec.vecList (fun N ↦ (Radial.points N).magnitudes) := by
  apply vecListBound ((Linear.bit.mul 256).add (Linear.fixed 3))
    (LogWidth.root.add (LogWidth.fixed 1))
  · intro N _
    simp only [Radial.points,Radial.build,Single.makeColumn,Array.size_ofFn]
  intro N hn i hi
  change Bounded _ ((Single.makeColumn (N.sqrt+1) (RootBank.prec N) (Radial.direct N)).getD i 0)
  rw [Single.columnEq _ _ _ hi]
  have hg := Radial.directGood (show 2 ≤ N by omega) (Radial.indexLt hn (Nat.le_of_lt_succ hi))
  have ht := RootBank.limit hn
  exact Width.vector (Width.outOf hg (show Cap (Radial.direct N i).bound 0 from capOne)
    (w := 256*precision N) (B := RootBank.prec N) (by omega)).2.2 le_rfl

theorem rotBound : Family Codec.vecList (fun N ↦ (Radial.points N).rotations) := by
  apply vecListBound ((Linear.bit.mul 256).add (Linear.fixed 3)) LogWidth.denominatorSize
  · intro N _
    simp only [Radial.points,Radial.build,RootBank.table,Array.size_ofFn]
  intro N hn i hi
  change Bounded _ ((RootBank.table (Level.denominator N) (RootBank.prec N)).getD i 0)
  rw [RootBank.tableEq _ hi]
  have hg := RootBank.splitGood (Nat.zero_lt_of_lt hi) i
  have ht := RootBank.limit hn
  exact Width.vector (Width.outOf hg
    (show Cap (RootBank.splitPhase (Level.denominator N) i).bound 0 from capOne)
    (w := 256*precision N) (B := RootBank.prec N) (by omega)).2.2 le_rfl

theorem points : Record (Codec.points.via Radial.points) :=
  record (magBound.pair rotBound)

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
