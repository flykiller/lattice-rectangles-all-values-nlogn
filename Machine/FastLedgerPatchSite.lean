import FastLedgerPatch

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Group
open Machine Machine.Mixed
variable {e' d' l r p' : ℕ}

namespace Patch
variable {xs ys : α → List ℤ} {idx size loc : α → ℕ} {value : α → ℤ}
variable {F : Codec γ} {A : α → ℕ → γ} {J : α → ℕ → ℕ} {B : α → ℕ → ℤ}

structure Site (X : Frame α) (n : α → ℕ) (xs : α → List ℤ) : Prop where
  loc : Located X n (fun x ↦ (xs x).length+2)

namespace Site
variable (h : Site X n xs)
include h

theorem before (idx : α → ℕ) : Extends (phase X n idx xs).world (X.before n) id := by
  refine Frame.Copy.earlier (h.loc.address (by intro;omega)) (fun _ ↦ rfl)
    (fun _ ↦ rfl) ?_
  intro x i hi
  exact Image.outside _ _ _ (Or.inl hi)

theorem count (hd : Num (X.before n).env size) (hi : ∀ x, idx x ≤ size x) :
    Num (phase X n idx xs).world.env idx := by
  have v := h.before idx
  refine readAt (p:=fun x ↦ n x+1) ((v.number h.loc.start).add (Num.const 1))
    (v.number hd) hi ?_ (fun _ _ ↦ clock ..)
  intro x hx
  have hs : X.Sound x := ⟨hx.large,hx.room⟩
  have hl := h.loc.low x hs
  have hu := h.loc.high x hs
  change base (X.N x) ≤ n x+1 ∧ n x+1 < X.space x
  omega

theorem span (idx : α → ℕ) (hx : Limited (X.before n) xs) :
    (phase X n idx xs).world.Span (fun x ↦ n x+2) xs := by
  refine Contains.span ?_ (((h.before idx).number h.loc.start).add (Num.const 2)) hx.widths
  refine ⟨fun x hs ↦ (h.loc.low x ⟨hs.large,hs.room⟩).trans (Nat.le_add_right ..),?_,?_⟩
  · intro x hs
    have := h.loc.high x ⟨hs.large,hs.room⟩
    change n x+2+(xs x).length ≤ X.space x
    omega
  · exact fun _ _ _ _ he ↦ Image.inside he _ _

theorem test (hd : Num (X.before n).env size) (hi : ∀ x, idx x ≤ size x) :
    Z (phase X n idx xs).world.env (fun x ↦ if idx x < size x then 1 else 0) :=
  Codec.testLt (h.count hd hi) ((h.before idx).number hd)

end Site
end Patch
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
