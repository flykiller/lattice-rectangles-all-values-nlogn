import FastPrepCases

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

/-- Start with cell zero. At each successor only the preceding cell must be read back. -/
structure Stream (W : World α) (e : Codec γ) (deflt : γ) (A : α → Array γ)
    (t : α → ℕ) : Prop where
  size : Num W.env (countOf A)
  small : SmallItems W e A
  first : Writer W (fun x ↦ e.pack ((A x).getD 0 deflt)) t
  next : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
    Num U.env i → (∀ y, i y+1 < (A (q y)).size) →
    e.view U (fun y ↦ (A (q y)).getD (i y) deflt) →
    Writer U (fun y ↦ e.pack ((A (q y)).getD (i y+1) deflt)) (fun y ↦ t (q y))

theorem Stream.extend (h : Stream W e deflt A t) (v : Extends U W q) :
    Stream U e deflt (fun y ↦ A (q y)) (fun y ↦ t (q y)) :=
  ⟨v.number h.size,h.small.extend v,h.first.extend v,fun u ↦ h.next (u.trans v)⟩

theorem getAt {B : Array γ} (hi : i < B.size) (z : γ) : B.getD i z = B[i] := by
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hi,Option.getD_some]

theorem Stream.successor (h : Stream (X.before n) e deflt A t) (hf : FixedWidth e k)
    (pl : X.Plan n e A) {q' : β → Item A} {i : β → ℕ}
    (hi : Num ((X.ItemWorld n e A).pull q').env i) (hk : ∀ y, (q' y).2.val = i y+1) :
    Writer ((X.ItemWorld n e A).pull q') (fun y ↦ e.pack (item A (q' y)))
      (fun y ↦ t (q' y).1) := by
  have v := Plan.valueView (X := X) (n := n) (e := e) (A := A)
  have hl (y : β) : i y + 1 < (A (q' y).1).size := by rw [← hk y]; exact (q' y).2.isLt
  have hh (y : β) := Nat.lt_of_succ_lt (hl y)
  have u := pl.previousView hf h.small hi hk hh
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
