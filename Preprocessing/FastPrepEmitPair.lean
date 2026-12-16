import FastPrepEmitLocations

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

variable {δ : Type} {d : Codec δ} {a' : α → γ} {b' : α → δ} {deflt : γ}

namespace Emits

theorem joinThen (h : Emits W (fun x ↦ e.pack (a' x)) t) (m : Measured e)
    (step : ∀ {β : Type} {U : World β} {q : β → α}, Extends U W q →
      e.view U (fun y ↦ a' (q y)) → Emits U (fun y ↦ ys (q y)) (fun y ↦ r (q y))) :
    Emits W (fun x ↦ World.join (e.pack (a' x)) (ys x)) (fun x ↦ t x+r x+1) := by
  constructor
  intro β Y q p v l b
  let z := fun y ↦ p y+1
  let xs := fun y ↦ e.pack (a' (q y))
  have vv := (Located.overHeader Y p).trans v
  have ext := Y.writtenBefore z xs
  have span := l.left.writtenSpan b.split.1.widths
  have hl := m (a' := fun y ↦ a' (q y)) span
  have hh := step (ext.trans vv) (e.load span)
  exact (h.put vv l.left b.split.1).header (hh.save (l.right hl) b.split.2) (l.finish hl)

theorem join (h : Emits W (fun x ↦ e.pack (a' x)) t) (m : Measured e)
    (g : Emits W ys r) :
    Emits W (fun x ↦ World.join (e.pack (a' x)) (ys x)) (fun x ↦ t x+r x+1) :=
  joinThen h m (fun v _ ↦ g.extend v)

theorem joinRight (h : Writer W xs t) (g : Emits W ys r) :
    Emits W (fun x ↦ World.join (xs x) (ys x)) (fun x ↦ t x+r x+1) := by
  constructor
  intro β Y q p v l b
  have vv := (Located.overHeader Y p).trans v
  have ext := Y.writtenBefore (fun y ↦ p y+1) (fun y ↦ xs (q y))
  have hl := (ext.trans vv).number h.length
  exact (h.put vv l.left).header (g.put (ext.trans vv) (l.right hl) b.split.2) (l.finish hl)

end Emits
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
