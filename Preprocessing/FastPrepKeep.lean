import FastPrepBranch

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

namespace Frame
variable {d : α → ℕ} {S : α → ℕ → Image} {cost uses : α → ℕ → ℕ}
  {guard body : Fragment} {L R C D : ℕ}

variable {xs ys : α → List ℤ}

theorem Contains.keep (h : X.Contains n xs)
    (hu : ∀ x, X.Sound x → ∀ i, i < (xs x).length →
      u x (n x+i) = X.data x (n x+i)) : (X.change u).Contains n xs := by
  refine ⟨fun x hx ↦ h.low x ⟨hx.large,hx.room⟩,fun x hx ↦ h.high x ⟨hx.large,hx.room⟩,?_⟩
  intro x hx i z he
  have hs : X.Sound x := ⟨hx.large,hx.room⟩
  exact (hu x hs i (List.getElem?_eq_some_iff.mp he).choose).trans (h.same x hs i z he)

theorem Contains.keepField (h : X.Contains n xs)
    (hp : ∀ x, X.Sound x → p x < n x ∨ n x + (xs x).length ≤ p x) (f : α → ℤ) :
    (X.change (X.putAt p f)).Contains n xs := by
  apply h.keep
  intro x hx i hi
  have := hp x hx
  exact Function.update_of_ne (by omega) _ _

theorem Contains.keepRange (h : X.Contains n xs)
    (hp : ∀ x, X.Sound x → p x + (ys x).length ≤ n x ∨ n x + (xs x).length ≤ p x) :
    (X.after p ys).Contains n xs := by
  apply h.keep
  intro x hx i hi
  have := hp x hx
  exact Image.outside _ _ _ (by omega)

theorem Contains.oldField (h : X.Contains n xs) (hn : Num X.world.env n)
    (hp : Num X.world.env p) (hw : X.world.Narrow f)
    (he : ∀ x, X.Sound x → (xs x)[p x]? = some (f x)) : Z X.world.env f := by
  refine read ?_ (hn.add hp) hw (fun x hx ↦ h.same x hx _ _ (he x hx))
  intro x hx
  have := (List.getElem?_eq_some_iff.mp (he x hx)).choose
  have hl := h.low x hx
  have hh := h.high x hx
  exact ⟨hl.trans (Nat.le_add_right _ _),(Nat.add_lt_add_left this _).trans_le hh⟩

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
