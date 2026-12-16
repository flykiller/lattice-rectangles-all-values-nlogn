import FastPrepWriter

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
namespace Frame
variable {W : World α} {U : World β} {q : β → α} {xs ys : α → List ℤ}


variable {A : α → Array γ} {e : Codec γ}

theorem Writer.append (h : Writer W xs t) (j : Writer W ys r) :
    Writer W (fun x ↦ xs x ++ ys x) (fun x ↦ t x + r x) := by
  refine ⟨(h.length.add j.length).eq (fun x ↦ (List.length_append).symm),?_⟩
  intro β Y q p v l
  have high (y : β) (hy : Y.Sound y) :
      p y + ((xs (q y)).length + (ys (q y)).length) ≤ Y.space y := by
    simpa only [List.length_append] using l.high y hy
  have first : Y.Located p (fun y ↦ (xs (q y)).length) :=
    ⟨l.low,fun y hy ↦ (Nat.add_le_add_left (Nat.le_add_right _ _) _).trans (high y hy),l.start⟩
  have ext := Y.writtenBefore p (fun y ↦ xs (q y))
  apply (h.put v first).append
  apply j.put (ext.trans v)
  refine ⟨?_,?_,ext.number (l.start.add (v.number h.length))⟩
  · intro y hy
    exact (l.low y ⟨hy.large,hy.room⟩).trans (Nat.le_add_right _ _)
  · intro y hy
    rw [Nat.add_assoc]
    exact high _ ⟨hy.large,hy.room⟩

theorem Writer.join (h : Writer W xs t) (j : Writer W ys r) :
    Writer W (fun x ↦ World.join (xs x) (ys x)) (fun x ↦ t x+r x+1) := by
  have hh := (Fields.single h.length.val).writer.append (h.append j)
  exact hh.bound (by intro x _; omega)

theorem Writer.both {δ : Type} {d e : Codec δ} {f' : α → δ}
    (h : Writer W (fun x ↦ d.pack (f' x)) t) (j : Writer W (fun x ↦ e.pack (f' x)) r) :
    Writer W (fun x ↦ (d.both e).pack (f' x)) (fun x ↦ t x+r x+1) := h.join j

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
