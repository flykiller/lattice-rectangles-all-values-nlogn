import FastPrepLeafColumn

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


namespace Leaves
open Nodal (orders)
variable {l : ℕ} {a' i' j' k' : α → ℕ} {P' : α → LeafKey}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ WidthProof.factor
  LeafBank.values LeafBank.stored LeafBank.material LeafBank.expCode LeafBank.scaleDepth

variable {d j : ℕ} {w' p' : Bool}
open Line.ZTransform
noncomputable section

def len (N : ℕ) := Frame.arrLen (Short.width N+1) 2
def cost (N : ℕ) := (precision N+4)*(Short.width N+1)+1
def both (N : ℕ) (u : LeafKey) (w : Bool) (d j : ℕ) :=
  (column N u w false d j,column N u w true d j)
def pairCode := Codec.vecList.pair Codec.vecList

theorem colLength (N : ℕ) (u : LeafKey) (w p : Bool) (d j : ℕ) :
    (Codec.vecList.pack (column N u w p d j)).length = len N := by
  change (Codec.vec.arrayWords _).length = _
  rw [Frame.FixedWidth.vec.length,colSize]
  rfl

theorem pairLength (N : ℕ) (u : LeafKey) (w : Bool) (d j : ℕ) :
    (pairCode.pack (both N u w d j)).length = len N+len N+1 := by
  simp only [pairCode,both,Codec.pairLength,colLength]

theorem colWriter (g : Data W P') (w p : Bool) (hd : d < orders) (j : ℕ) :
    Frame.Writer W (fun x ↦ Codec.vecList.pack (column (W.N x) (P' x) w p d j))
      (fun x ↦ cost (W.N x)) := by
  apply ((colStream g w p hd j).writer Frame.FixedWidth.vec).bound
  intro x _
  rw [colSize]
  exact le_rfl

theorem pairWriter (g : Data W P') (w : Bool) (hd : d < orders) (j : ℕ) :
    Frame.Writer W (fun x ↦ pairCode.pack (both (W.N x) (P' x) w d j))
      (fun x ↦ cost (W.N x)+cost (W.N x)+1) :=
  (colWriter g w false hd j).join (colWriter g w true hd j)

end
end Leaves
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
