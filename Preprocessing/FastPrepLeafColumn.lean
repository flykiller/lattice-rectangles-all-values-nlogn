import FastPrepLeafIncrement

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 160000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Leaves
open Nodal (orders)
variable {l : ℕ} {a' i' j' k' : α → ℕ} {P' : α → LeafKey}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ WidthProof.factor
  LeafBank.values LeafBank.stored LeafBank.material LeafBank.expCode LeafBank.scaleDepth

variable {d j : ℕ} {w' p' : Bool}
open Line.ZTransform
noncomputable section

def column (N : ℕ) (u : LeafKey) (w p : Bool) (d j : ℕ) :=
  LeafBank.column matrixBits orders N (LeafBank.values N w)
    (LeafBank.phases orders (phaseBits N)) u p d j

theorem colSize (N : ℕ) (u : LeafKey) (w p : Bool) (d j : ℕ) :
    (column N u w p d j).size = Short.width N+1 := by
  rw [column,LeafBank.column,(Build.fillSpec ..).1,Line.scanSize]

theorem colBound (W : World α) (P : α → LeafKey) (w p : Bool) (hd : d < orders) (j : ℕ) :
    Frame.SmallItems W Codec.vec (fun x ↦ column (W.N x) (P x) w p d j) := by
  obtain ⟨D,s⟩ := (BSize.Linear.bit.mul WidthProof.factor).power.add (LogWidth.fixed 2)
  apply Frame.SmallItems.ofGet (z := 0)
  refine ⟨D,?_⟩
  intro x hx i hi
  rw [colSize] at hi
  have ht := WidthProof.cacheCap hx (Nat.le_of_lt_succ hi) w p (P x) hd j
  rw [column,LeafBank.evaluatedColumn]
  exact ((BSize.vecWord (Width.vector (fitsOfCap ht) (WidthProof.sizes hx).leaf)).up
    (s _ hx)).width

theorem firstCell (W : World α) (P : α → LeafKey) (w p : Bool) (d j : ℕ) :
    Frame.Writer W
      (fun x ↦ Codec.vec.pack ((column (W.N x) (P x) w p d j).getD 0 0))
      (fun x ↦ precision (W.N x)) := by
  apply (Frame.Values.const W (Codec.vec.pack 0)).writer.eq
  intro x
  rw [column,LeafBank.column,(Build.fillSpec ..).1,Frame.scanZero]

theorem colStream (g : Data W P') (w p : Bool) (hd : d < orders) (j : ℕ) :
    Frame.Stream W Codec.vec 0 (fun x ↦ column (W.N x) (P' x) w p d j)
      (fun x ↦ precision (W.N x)) := by
  refine ⟨((side g.toGrid).add (Num.const 1)).eq (fun x ↦ (colSize ..).symm),
    colBound W P' w p hd j,firstCell ..,?_⟩
  intro β U q i v hi hl prev
  have t := step (g.extend v) (hi.add (Num.const 1)) (fun y ↦ by
    have hu := hl y
    rw [colSize] at hu
    rw [v.size]
    exact Nat.le_of_lt_succ hu) w p d j
  have old : V U.env (fun y ↦ (column (W.N (q y)) (P' (q y)) w p d j).getD (i y) 0) := prev
  have r := t.add ⟨scalar old.re,scalar old.im⟩
  refine ((Frame.Values.vector r).writer.eq ?_).bound ?_
  · intro y
    have hu := hl y
    rw [colSize] at hu
    rw [v.size]
    simp only [column,LeafBank.column,(Build.fillSpec ..).1,Frame.scanNext _ _ (Nat.le_of_lt_succ hu)]
  · intro y _
    rw [v.size]

end
end Leaves
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
