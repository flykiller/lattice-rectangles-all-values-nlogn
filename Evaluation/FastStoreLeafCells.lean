import FastStoreLeafTips
import FastLeafCacheWidth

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
open LeafBank
attribute [local irreducible] LeafBank.material LeafBank.stored LeafBank.values WidthProof.factor
variable {P : LeafKey} {w p : Bool}

noncomputable def leafColumnCost (N : ℕ) :=
  Enclosed.cost (leafM N+1) (2^(WidthProof.factor*precision N)+2)

theorem leafColumnWidth : LogWidth leafColumnCost :=
  cost (leafSize.add (LogWidth.fixed 1))
    ((Linear.bit.mul WidthProof.factor).power.add (LogWidth.fixed 2))

theorem leafColumn (hn : 2^32 ≤ N) (P : LeafKey) (w p : Bool) (hi : i < orders) (j : ℕ) :
    Enclosed (leafColumnCost N) (Codec.vecList.pack (LeafBank.write N P w p i j).out) := by
  have he : (LeafBank.write N P w p i j).out.size = leafM N+1 := by
    rw [LeafBank.write,Fixed.accumulate,(Build.fillSpec ..).1,scanSize]
  apply Enclosed.arrayD (d := Codec.vec) 0 _ he.le
  intro u hu
  rw [he] at hu
  have ht := WidthProof.cacheCap hn (Nat.le_of_lt_succ hu) w p P hi j
  exact vecWord (Width.vector (fitsOfCap ht) (WidthProof.sizes hn).leaf)

noncomputable def leafCellsCost (N : ℕ) :=
  Enclosed.cost orders (Enclosed.cost orders (leafColumnCost N + leafColumnCost N + 1))

theorem leafCellsWidth : LogWidth leafCellsCost :=
  cost (LogWidth.fixed orders) (cost (LogWidth.fixed orders)
    ((leafColumnWidth.add leafColumnWidth).add (LogWidth.fixed 1)))

theorem leafCells (hn : 2^32 ≤ N) (w : Bool) (P : LeafKey) :
    Enclosed (leafCellsCost N)
      (((Codec.vecList.pair Codec.vecList).plane (#[],#[])).pack (LeafBank.stored N w P).cells) := by
  have hs : MaxPlane orders orders (LeafBank.stored N w P).cells := by
    unfold MaxPlane
    simp only [LeafBank.stored,LeafBank.leaf,Array.size_ofFn]
    refine ⟨le_rfl,fun i hi ↦ ?_⟩
    rw [tabGet _ _ hi,Array.size_ofFn]
    exact hi
  apply planeBound (d := Codec.vecList.pair Codec.vecList) (#[],#[]) hs
  intro i hi j hj
  have hd := hi.trans_le hs.1
  have hj' : j < i+1 := by
    simp only [LeafBank.stored,LeafBank.leaf,tabGet _ _ hd,Array.size_ofFn] at hj
    exact hj
  change Enclosed _ ((Codec.vecList.pair Codec.vecList).pack
    (Fixed.fetchPair (LeafBank.stored N w P) i j))
  rw [LeafBank.pairEq _ _ _ hd hj']
  exact (leafColumn hn P w false hd j).joined (leafColumn hn P w true hd j)

noncomputable def leafCost (N : ℕ) := tipCount N + leafCellsCost N + 1

theorem leafCostWidth : LogWidth leafCost := (tipWidth.add leafCellsWidth).add (LogWidth.fixed 1)

theorem leaf (hn : 2^32 ≤ N) (w : Bool) (P : LeafKey) :
    Enclosed (leafCost N) (Codec.leaf.pack (LeafBank.stored N w P)) :=
  (leafTips N w P).joined (leafCells hn w P)

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
