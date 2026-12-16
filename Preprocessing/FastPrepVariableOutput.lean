import FastPrepMeasureLinks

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

/-- Sequential output with a size determined during the write. Bounds are
    inherited from the whole packed table. -/
structure Emits (W : World α) (xs : α → List ℤ) (t : α → ℕ) : Prop where
  put : ∀ {β : Type} {Y : Frame β} {q : β → α} {p : β → ℕ},
    Extends (Y.before p) W q → Y.Located p (fun y ↦ (xs (q y)).length) →
    Limited (Y.before p) (fun y ↦ xs (q y)) → Y.Saves p (fun y ↦ xs (q y)) (fun y ↦ t (q y))

theorem Writer.emit (h : Writer W xs t) : Emits W xs t := ⟨fun v l _ ↦ h.put v l⟩

namespace Emits

theorem save (h : Emits (X.before n) xs t)
    (l : X.Located n (fun x ↦ (xs x).length)) (hl : Limited (X.before n) xs) : X.Saves n xs t :=
  h.put (q := id) ⟨fun _ ↦ rfl,fun a ↦ a⟩ l hl

theorem extend (h : Emits W xs t) (v : Extends U W q) :
    Emits U (fun y ↦ xs (q y)) (fun y ↦ t (q y)) :=
  ⟨fun e l b ↦ h.put (e.trans v) l b⟩

theorem eq (h : Emits W xs t) (he : ∀ x, xs x = ys x) :
    Emits W ys t := (funext he) ▸ h

theorem bound (h : Emits W xs t) (he : ∀ x, 2^32 ≤ W.N x → t x ≤ r x) :
    Emits W xs r := by
  constructor
  intro β Y q p v l b
  exact Builds.bound (h.put v l b) (fun y hy ↦ he _ (by rw [← v.size]; exact hy.large))

theorem supply {f' : ℕ → γ}
    (h : Emits (X.before n) (fun x ↦ e.pack (f' (X.N x))) t)
    (l : X.Located n (fun x ↦ (e.pack (f' (X.N x))).length)) (hb : BSize.Family e f') :
    X.Supplies n e (fun x ↦ f' (X.N x)) t :=
  ⟨h.save l (Limited.ofFamily hb _),l.writtenView hb⟩

theorem regular (h : Measured e) (s : Num W.env (countOf A))
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (hi : ∀ y, i y < (A (q y)).size) →
      Emits U (fun y ↦ e.pack ((A (q y))[i y]'(hi y))) (fun y ↦ t (q y))) :
    Emits W (fun x ↦ e.arrayWords (A x)) (fun x ↦ (t x+3)*(A x).size+1) := by
  constructor
  intro β Y q p v l b
  let B := fun y ↦ A (q y)
  have pl : Y.Plan p e B := ⟨l,v.number s⟩
  have ext := Plan.valueView (X := Y) (n := p) (e := e) (A := B)
  have ho := pl.measuredLinks b h
  apply pl.array (cost := fun y _ ↦ t (q y)) (uses := fun y i ↦ (t (q y)+3)*i) ho
  · have hl := b.move ext.size
    exact (step (ext.trans v) pl.itemNumber (fun y ↦ y.2.isLt)).save (pl.locatedItem ho)
      (hl.get (n := fun y ↦ y.2.val) (fun y ↦ y.2.isLt))
  · intro y _ i _
    rw [Nat.mul_succ,Nat.add_comm]

end Emits
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
