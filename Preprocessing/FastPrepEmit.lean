import FastPrepFields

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


theorem writtenBefore (X : Frame α) (n : α → ℕ) (xs : α → List ℤ) :
    Extends ((X.after n xs).before (fun x ↦ n x+(xs x).length)) (X.before n) id := by
  refine advanceTo (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ Nat.le_add_right _ _) ?_
  exact fun _ _ _ hi ↦ Image.outside _ _ _ (Or.inl hi)

theorem Fields.emit (h : Fields W xs) (loc : X.Located n (fun x ↦ (xs x).length))
    (d : Extends (X.before n) W id) :
    X.Saves n xs (fun _ ↦ 1) := by
  induction h generalizing X n with
  | nil => exact X.idle
  | @cons f xs head tail ih =>
    let Y := X.after n (fun x ↦ [f x])
    let p := fun x ↦ n x+1
    have hu : Extends (Y.before p) (X.before n) id := X.writtenBefore n _
    have hl : Y.Located p (fun x ↦ (xs x).length) := by
      refine ⟨?_,?_,(hu.number loc.start).add (Num.const 1)⟩
      · exact fun x hx ↦ (loc.low x ⟨hx.large,hx.room⟩).trans (Nat.le_succ _)
      · intro x hx
        have := loc.high x ⟨hx.large,hx.room⟩
        rw [List.length_cons] at this
        show n x+1+(xs x).length ≤ X.space x
        omega
    have hs := write (loc.address (by intro x; exact Nat.succ_pos _))
      (loc.full.number loc.start) (loc.full.scalar (d.scalar head))
    exact hs.next (ih hl (hu.trans d))

theorem Fields.save (h : Fields (X.before n) xs)
    (loc : X.Located n (fun x ↦ (xs x).length)) : X.Saves n xs (fun _ ↦ 1) :=
  h.emit loc ⟨fun _ ↦ rfl,fun x ↦ x⟩

theorem Plan.flat {e : Codec γ} {A : α → Array γ} (h : X.Plan n e A) (he : FixedWidth e k)
    (hf : Fields ((X.newLink n e A).before (position n e A)) (fun y ↦ e.pack (item A y))) :
    X.Saves n (fun x ↦ e.arrayWords (A x)) (fun x ↦ 4*(A x).size+1) :=
  he.array (j := 1) h (hf.save (h.locatedItem (he.links h)))

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
