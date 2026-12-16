import FastPrepWriterShape

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 122000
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

def strip (N : ℕ) (u : LeafKey) (w : Bool) (d : ℕ) :=
  Array.ofFn (fun j : Fin (d+1) ↦ both N u w d j.val)
def triangle (N : ℕ) (u : LeafKey) (w : Bool) :=
  Array.ofFn (fun d : Fin orders ↦ strip N u w d.val)

def pairCost (N : ℕ) := cost N+cost N+1
def stripCost (N : ℕ) := orders*pairCost N+2
def triangleCost (N : ℕ) := orders*stripCost N+2

def stripCode := pairCode.array (#[],#[])
def triCode := stripCode.array #[]
def stripLength (N d : ℕ) := Frame.arrLen (d+1) (len N+len N+1)
def triLength (N : ℕ) := orders+(∑ d : Fin orders, stripLength N d.val)+1

theorem stripSize (N : ℕ) (u : LeafKey) (w : Bool) (d : ℕ) :
    (stripCode.pack (strip N u w d)).length = stripLength N d :=
  Frame.tabLength (d+1) (pairLength N u w d)

theorem triangleSize (N : ℕ) (u : LeafKey) (w : Bool) :
    (triCode.pack (triangle N u w)).length = triLength N :=
  Frame.finiteLength (e := stripCode) (f' := fun d : Fin orders ↦ strip N u w d.val)
    (r' := fun d ↦ stripLength N d.val) (fun d ↦ stripSize N u w d)

theorem stripWriter (g : Data W P') (w : Bool) (hd : d < orders) :
    Frame.Writer W (fun x ↦ stripCode.pack (strip (W.N x) (P' x) w d))
      (fun x ↦ stripCost (W.N x)) := by
  apply (Frame.Writer.finite (k := d+1) (e := pairCode)
    (f' := fun x j ↦ both (W.N x) (P' x) w d j.val)
    (t := fun x ↦ pairCost (W.N x)) (fun j ↦ pairWriter g w hd j.val)).bound
  intro x _
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _

theorem triangleWriter (g : Data W P') (w : Bool) :
    Frame.Writer W (fun x ↦ triCode.pack (triangle (W.N x) (P' x) w))
      (fun x ↦ triangleCost (W.N x)) :=
  Frame.Writer.finite (k := orders) (e := stripCode) (t := fun x ↦ stripCost (W.N x))
    (f' := fun x d ↦ strip (W.N x) (P' x) w d.val) (fun d ↦ stripWriter g w d.isLt)

end
end Leaves
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
