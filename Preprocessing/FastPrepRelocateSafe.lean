import FastPrepRelocateBound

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


namespace Relocate
open Cells.Setup.Frame Directory Assembly

noncomputable def count (X : Frame α) := fun x ↦ width (X.N x)

noncomputable def current (X : Frame α) := X.running 0 (count X) (contents X)

noncomputable def elem (X : Frame α) (y : Step (count X)) :=
  (words (X.N y.1))[y.2.val]'y.2.isLt

theorem unread (X : Frame α) (hx : X.Sound x) (i : ℕ) :
    X.indexed 0 (contents X) x i (fromAddr (X.N x)+i) =
      X.data x (fromAddr (X.N x)+i) := by
  have g : X.slot 0 x < divisionSpace (X.N x) := gap hx.large (by decide)
  have := above (X.N x)
  rw [indexed,Function.update_of_ne (by omega),contents]
  apply Image.outside
  exact Or.inr (Nat.add_le_add this (List.length_take_le _ _))

theorem AtStart.bounds (h : AtStart X) (y : Step (count X)) (hy : (current X).Sound y) :
    base (X.N y.1) ≤ divisionSpace (X.N y.1)+y.2.val ∧
    divisionSpace (X.N y.1)+y.2.val ≤ fromAddr (X.N y.1)+y.2.val ∧
    fromAddr (X.N y.1)+y.2.val < X.space y.1 := by
  have t := h.extent y.1 ⟨hy.large,hy.room⟩
  have g := gap hy.large (by decide : 0 ≤ 2)
  have ht := Nat.add_le_add_right (above (X.N y.1)) y.2.val
  refine ⟨?_,ht,?_⟩
  · exact g.le.trans (Nat.le_add_right _ _)
  · rw [← limitEq] at t
    exact (Nat.add_lt_add_left y.2.isLt (fromAddr _)).trans_le t

theorem AtStart.get (h : AtStart X) (g : Pointers X)
    (hi : Num (current X).world.env (fun y ↦ y.2.val)) :
    Z (current X).world.env (elem X) := by
  have hp : Pointers (current X) := g.stage (count X) 0
  apply Frame.read _ (hp.start.add hi)
  · obtain ⟨D,s⟩ := Directory.bounded
    exact ⟨D,fun y hy ↦ s _ hy _ (List.getElem_mem y.2.isLt)⟩
  · intro y hy
    exact (unread X (x := y.1) ⟨hy.large,hy.room⟩ y.2.val).trans
      (h.word ⟨hy.large,hy.room⟩ (List.getElem?_eq_getElem y.2.isLt))
  · intro y hy
    obtain ⟨a,b,c⟩ := h.bounds y hy
    exact ⟨a.trans b,c⟩

end Relocate
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
