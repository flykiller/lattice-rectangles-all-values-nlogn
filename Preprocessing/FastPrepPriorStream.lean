import FastPrepPriorPacked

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

variable {deflt : γ}

theorem Saves.splitCase {b : α → Prop} [∀ x, Decidable (b x)]
    (l : X.Located n (fun x ↦ (xs x).length)) (bd : Limited (X.before n) xs)
    (h : Z (X.before n).env (fun x ↦ if b x then 1 else 0))
    (yes : Emits ((X.before n).pull (Subtype.val (p := b)))
      (fun y ↦ xs y.val) (fun y ↦ t y.val))
    (no : Emits ((X.before n).pull (Subtype.val (p := fun x ↦ ¬b x)))
      (fun y ↦ xs y.val) (fun y ↦ t y.val)) :
    X.Saves n xs (fun x ↦ t x+1) := by
  apply branch (b := b) (t := t) (l.full.scalar h)
  · exact yes.put (X.pullBefore n _) (l.pull _) (bd.move (restrictBefore X n).size)
  · exact no.put (X.pullBefore n _) (l.pull _) (bd.move (restrictBefore X n).size)

structure Sequential (W : World α) (e : Codec γ) (deflt : γ) (A : α → Array γ)
    (t : α → ℕ) : Prop where
  size : Num W.env (countOf A)
  first : Emits W (fun x ↦ e.pack ((A x).getD 0 deflt)) t
  next : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
    Num U.env i → (∀ y, i y+1 < (A (q y)).size) →
    Packed U e (fun y ↦ (A (q y)).getD (i y) deflt) →
    Emits U (fun y ↦ e.pack ((A (q y)).getD (i y+1) deflt)) (fun y ↦ t (q y))

theorem Sequential.extend (h : Sequential W e deflt A t) (v : Extends U W q) :
    Sequential U e deflt (fun y ↦ A (q y)) (fun y ↦ t (q y)) :=
  ⟨v.number h.size,h.first.extend v,fun u ↦ h.next (u.trans v)⟩

theorem Sequential.successor (h : Sequential (X.before n) e deflt A t)
    (pl : X.Plan n e A) (bd : Limited (X.before n) (fun x ↦ e.arrayWords (A x)))
    {q' : β → Item A} {i : β → ℕ}
    (hi : Num ((X.ItemWorld n e A).pull q').env i) (hk : ∀ y, (q' y).2.val = i y+1) :
    Emits ((X.ItemWorld n e A).pull q') (fun y ↦ e.pack (item A (q' y)))
      (fun y ↦ t (q' y).1) := by
  have v := Plan.valueView (X := X) (n := n) (e := e) (A := A)
  have hl (y : β) : i y + 1 < (A (q' y).1).size := by rw [← hk y]; exact (q' y).2.isLt
  have hh (y : β) := Nat.lt_of_succ_lt (hl y)
  have u := pl.priorPacked bd hi hk hh
  have he : (fun y ↦ (A (q' y).1)[i y]'(hh y)) =
      (fun y ↦ (A (q' y).1).getD (i y) deflt) := funext (fun y ↦ (getAt (hh y) _).symm)
  rw [he] at u
  apply (h.next (v.pull q') hi hl u).eq
  intro y
  rw [← hk y,getAt (q' y).2.isLt]
  rfl

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
