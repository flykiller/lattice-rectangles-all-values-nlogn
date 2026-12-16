import FastLedgerSite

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
namespace Layers
variable {xs ys : α → List ℤ} {idx size : α → ℕ}

namespace Site
variable (h : Site X n xs)

theorem behind (X : Frame α) (n idx : α → ℕ) (xs ys : α → List ℤ) :
    Extends ((last X n idx xs ys).before (part n)) (X.before n) id := by
  refine advanceTo (fun _ => rfl) (fun _ => rfl) (fun _ _ => Nat.le_add_right _ _) ?_
  intro x _ i hi
  change i < n x at hi
  change ((now X n idx xs).data x).fill (n x+3+(xs x).length) (ys x) i = X.data x i
  rw [Image.outside _ _ _ (by omega),prior _ _ _ _ _ hi]

include h
theorem mirror (idx : α → ℕ) (he : ∀ x, (xs x).length = (ys x).length)
    (hu : Limited (X.before n) ys) : Mirror.Job (last X n idx xs ys) (part n) ys := by
  have v := behind X n idx xs ys
  refine ⟨⟨?_,?_,(v.number h.loc.start).add (Num.const 2)⟩,
    (v.number h.size).eq he,?_,hu,?_⟩
  · intro x hx
    exact (h.loc.low x ⟨hx.large,hx.room⟩).trans (Nat.le_add_right _ _)
  · intro x hx
    have := h.loc.high x ⟨hx.large,hx.room⟩
    change n x+2+((ys x).length+1) ≤ X.space x
    rw [← he x];omega
  · intro x hx
    have := h.loc.high x ⟨hx.large,hx.room⟩
    change n x+2+1+(ys x).length+(ys x).length ≤ X.space x
    rw [← he x];omega
  · intro x _ i z hz
    rw [← he x]
    exact Image.inside hz _ _

theorem post (idx : α → ℕ) (ys : α → List ℤ) :
    Extends (copied X n idx xs ys).world (X.before n) id := by
  refine Frame.Copy.earlier (h.loc.address (by intro;omega)) (fun _ => rfl) (fun _ => rfl) ?_
  intro x i hi
  change i < n x at hi
  rw [still _ _ _ _ _ _ (by omega),prior _ _ _ _ _ hi];rfl

theorem inc (hd : Num (X.before n).env size) (hi : ∀ x, idx x ≤ size x)
    (he : ∀ x, (xs x).length = (ys x).length) :
    (copied X n idx xs ys).Builds (now X n (fun x ↦ idx x+1) ys).data (fun _ ↦ 1) := by
  have v := h.post idx ys
  have ha : (copied X n idx xs ys).Address (clock n) := by
    intro x hx
    have hl := h.loc.low x ⟨hx.large,hx.room⟩
    have hu := h.loc.high x ⟨hx.large,hx.room⟩
    change base (X.N x) ≤ n x+1 ∧ n x+1 < X.space x
    omega
  have hs : Num (copied X n idx xs ys).world.env (clock n) := (v.number h.loc.start).add (Num.const 1)
  have hc : Num (copied X n idx xs ys).world.env idx := by
    apply readAt hs (v.number hd) hi ha
    intro x _
    rw [still _ _ _ _ _ _ (by unfold clock;omega)]
    exact cursor ..
  apply (Frame.write ha hs (hc.add (Num.const 1)).val).eq
  intro x _ i _ _
  exact congrFun (swap (X.data x) (n x) (idx x) (he x)) i

end Site
end Layers
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
