import FastLedgerAdvance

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
variable {F : Codec γ} {A : α → ℕ → γ} {D : α → ℕ → ℕ}

def footprint (F : Codec γ) (A : α → ℕ → γ) (x : α) :=
  3+(F.pack (A x 0)).length+(F.pack (A x 0)).length

def process (X : Frame α) (n : α → ℕ) (F : Codec γ) (A : α → ℕ → γ) (x : α) (i : ℕ) :=
  (X.data x).fill (n x) (pair i (F.pack (A x i)))

def price (F : Codec γ) (A : α → ℕ → γ) (D : α → ℕ → ℕ) (x : α) (i : ℕ) :=
  D x i + (2*(F.pack (A x (i+1))).length+2)+1

theorem Plan.edge (h : Plan (X.before n) F size A D)
    (l : X.Located n (footprint F A)) (hi : ∀ x, idx x ≤ size x) :
    Site X n (fun x ↦ F.pack (A x (idx x))) := by
  obtain ⟨c,hc⟩ := h.small
  refine ⟨⟨l.low,?_,l.start⟩,h.width.eq (fun x => (h.same _ _ (hi x)).symm),
    ⟨c,fun x hx => hc x hx _ (hi x)⟩⟩
  intro x hx
  rw [h.same _ _ (hi x)]
  exact l.high x hx

theorem basePull (X : Frame α) (n : α → ℕ) (q : β → α) :
    Extends ((X.pull q).before (fun y ↦ n (q y))) (X.before n) q :=
  advanceTo (fun _ => rfl) (fun _ => rfl) (fun _ _ => le_rfl) (fun _ _ _ _ => rfl)

theorem Plan.test (h : Plan (X.before n) F size A D) (l : X.Located n (footprint F A)) :
    (X.after n (fun x ↦ pair 0 (F.pack (A x 0)))).CanTest size (process X n F A) := by
  let β := Step (fun x => size x+1)
  let q := (Sigma.fst : β → α)
  let idx := fun y : β => y.2.val
  have hi (y : β) : idx y ≤ size (q y) := Nat.le_of_lt_succ y.2.isLt
  have t := h.extend (basePull X n q)
  exact (t.edge (l.pull q) hi).test t.count hi

theorem Plan.one (h : Plan (X.before n) F size A D) (l : X.Located n (footprint F A)) :
    ((X.after n (fun x ↦ pair 0 (F.pack (A x 0)))).stage size (process X n F A)).Builds
      (nextImage size (process X n F A)) (prices size (price F A D)) := by
  let β := Step size
  let q := (Sigma.fst : β → α)
  let idx := fun y : β => y.2.val
  let xs := fun y : β => F.pack (A (q y) (idx y))
  let ys := fun y : β => F.pack (A (q y) (idx y+1))
  have hi (y : β) : idx y < size (q y) := y.2.isLt
  have t := h.extend (basePull X n q)
  have f := t.edge (l.pull q) (fun y => (hi y).le)
  have g := t.edge (l.pull q) (fun y => hi y)
  have v := Site.before (X.pull q) (fun y => n (q y)) xs idx
  have hw := t.move v (f.clockNum t.count (fun y => (hi y).le)) hi ⟨_,f.span idx⟩
  have he (y : β) : (xs y).length = (ys y).length :=
    (h.same _ _ (hi y).le).trans (h.same _ _ (hi y)).symm
  exact f.advance t.count (fun y => (hi y).le) he g.limited hw

end Layers
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
