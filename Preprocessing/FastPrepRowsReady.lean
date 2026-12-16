import FastPrepMatrix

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
variable {e : Codec γ} {B : α → Array (Array γ)} {deflt : γ}
variable {q : β → Item B} {idx : β → ℕ}

namespace Plan

/-- The writer and the reader use the very same array representation. -/
theorem nestedReady (h : X.Plan n (e.array deflt) B)
    (hw : ∃ D, ∀ x, 2^32 ≤ X.N x → ∀ z ∈ (e.array deflt).arrayWords (B x),
      Width.Small (D*precision (X.N x)) z) :
    let Y := X.after n (fun x ↦ (e.array deflt).arrayWords (B x))
    (e.array deflt).ArrayView Y.world B := by
  let ys := fun x ↦ (e.array deflt).arrayWords (B x)
  have hc := X.contains n ys h.low h.high
  have he : Extends (X.after n ys).world (X.before n) id := by
    refine h.prior (fun _ ↦ rfl) (fun _ ↦ rfl) ?_
    intro x i hi
    exact Image.outside _ _ _ (Or.inl hi)
  exact view (d := (e.array deflt).array #[]) (y := B) hc (he.number h.start) hw

theorem nestedCertificate (h : X.Plan n (e.array deflt) B) (hs : X.Short (e.array deflt) B)
    (hw : FixedWidth e k)
    (hc : Num ((X.newLink n (e.array deflt) B).before (position n (e.array deflt) B)).env
      (countOf (item B)))
    (step : let Y := X.newLink n (e.array deflt) B
            let p := position n (e.array deflt) B
            (Y.newLink p e (item B)).Saves (position p e (item B))
              (fun z ↦ e.pack (item (item B) z)) (fun _ ↦ j))
    (hb : ∃ D, ∀ x, 2^32 ≤ X.N x → ∀ z ∈ (e.array deflt).arrayWords (B x),
      Width.Small (D*precision (X.N x)) z) :
    let ys := fun x ↦ (e.array deflt).arrayWords (B x)
    X.Saves n ys (fun x ↦ (j+4)*((e.array deflt).contents (B x)).length+1) ∧
      (e.array deflt).ArrayView (X.after n ys).world B :=
  ⟨h.nested hs hw hc step,h.nestedReady hb⟩

end Plan
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
