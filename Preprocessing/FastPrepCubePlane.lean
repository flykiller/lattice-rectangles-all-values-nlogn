import FastPrepCubeShape

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 130000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Cubes
open Nodal (orders)
variable {l : ℕ} {a' i' j' k' : α → ℕ} {w' : Bool}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ WidthProof.factor
  Words.rowSigned

open Cells.Setup.Frame (arrLen arrTime)
noncomputable section

structure Grid (W : World α) : Prop where
  input : Num W.env W.N
  root : Num W.env (fun x ↦ (W.N x).sqrt)

theorem Grid.extend (h : Grid W) (v : Frame.Extends U W q) : Grid U :=
  ⟨(v.number h.input).eq (fun y ↦ (v.size y).symm),
    (v.number h.root).eq (fun y ↦ congrArg Nat.sqrt (v.size y).symm)⟩

theorem Grid.count (h : Grid W) : Num W.env (fun x ↦ axis (W.N x)) :=
  ((Num.const 514).mul (Scale.radius h.input)).add (Num.const 1)

theorem Grid.width (h : Grid W) : Num W.env (fun x ↦ segLen (W.N x)) :=
  Frame.arrLenNum (h.root.add (Num.const 1)) (Num.const vectorLength)

theorem Grid.high (h : Grid W) : Num W.env (fun x ↦ height (W.N x)) :=
  (Scale.precisionAt h.input).add (Num.const 1)

theorem writeSeg (g : Grid W) (h : Indices W a' i' j') (hl : l = 1 ∨ l = 2) (w : Bool) :
    Frame.Writer W (fun x ↦ segments.pack (seg l w (a' x) (i' x) (W.N x) (j' x)))
      (fun x ↦ segTime (W.N x)) := by
  apply ((stream h g.input g.root hl w).writer fixedVector).bound
  intro x _
  rw [size]
  exact le_rfl

theorem writePlane (g : Grid W) (ha : Num W.env a') (hb : ∀ x, a' x ≤ precision (W.N x))
    (hi : Num W.env i') (ht : ∀ x, i' x < axis (W.N x)) (hl : l = 1 ∨ l = 2) (w : Bool) :
    Frame.Writer W (fun x ↦ planes.pack (plane l w (a' x) (W.N x) (i' x)))
      (fun x ↦ planeTime (W.N x)) := by
  apply Frame.Writer.bySize (e := segments) (f' := fun x ↦ seg l w (a' x) (i' x))
    (c' := segTime) (fun x ↦ segSize l w (a' x) (i' x)) g.width g.count
  intro β U q j v hj hh
  refine writeSeg (g.extend v) ⟨v.number ha,v.number hi,hj,?_,?_,?_⟩ hl w
  · intro y
    rw [v.size]
    exact hb _
  · intro y
    rw [v.size]
    exact Nat.le_of_lt_succ (ht _)
  · exact fun y ↦ Nat.le_of_lt_succ (hh y)
end
end Cubes
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
