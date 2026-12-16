import FastStoreStages
import FastReadyCertificate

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
open Level Transfer
attribute [local irreducible] Transfer.line RadialNode.nodes LeafPath.computedTree
variable {A : ℕ → Weights} {H D m r b t : ℕ} {w p : Bool} {V : BankZ} {G : ChildZ} {q : ReadZ}

def pileCost (B L : ℕ) :=
  Enclosed.cost 3 (B+1+Enclosed.cost 94 (2^(10*L)+2)+1)

theorem coeffs {s : Coeffs} (hs : s.size = 94)
    (ht : TransferWidth.CoeffOK (2^(10*L)) s) :
    Enclosed (Enclosed.cost 94 (2^(10*L)+2)) (Codec.vecList.pack s) := by
  apply Enclosed.arrayD (d := Codec.vec) (a := s) 0 _ hs.le
  intro i hi
  rw [hs] at hi
  have hh := ht ⟨i,hi⟩
  apply vecWord
  exact ⟨by simpa only [Width.Small,TransferWidth.Scalar,Nat.cast_pow,Nat.cast_ofNat] using hh.1,
    by simpa only [Width.Small,TransferWidth.Scalar,Nat.cast_pow,Nat.cast_ofNat] using hh.2⟩

theorem pile {s : Pile} (hv : TagsOK B s) (hs : Level.Sized H s)
    (ht : TransferWidth.PileOK (2^(10*L)) s ∧ s.length ≤ 3) :
    Enclosed (pileCost B L) (Codec.pile.pack s) := by
  apply Enclosed.array (d := Codec.unsigned.pair Codec.vecList) (a := s.toArray)
  · intro x hx
    rw [List.mem_toArray] at hx
    exact (scalarNat (hv x hx)).joined (coeffs (hs.2 x hx) (ht.1 x hx))
  · simpa only [List.size_toArray] using ht.2

theorem pileSize {f : ℕ → ℕ} (h : Linear f) :
    LogWidth (fun N ↦ pileCost (tagLimit N) (f N)) :=
  cost (LogWidth.fixed 3) (((tagWidth.add (LogWidth.fixed 1)).add
    (cost (LogWidth.fixed 94) ((h.mul 10).power.add (LogWidth.fixed 2)))).add
      (LogWidth.fixed 1))

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
