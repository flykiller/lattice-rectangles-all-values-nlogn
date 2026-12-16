import FastPrepChartFit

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

variable {d : α → ℕ} {a' : α → ℕ → ℤ}

theorem Extends.narrow (h : Extends U W q) (g : W.Narrow f) : U.Narrow (fun y ↦ f (q y)) := by
  obtain ⟨D,s⟩ := g
  exact ⟨D,fun y ↦ by rw [h.size]; exact s _⟩

def replaceOne (X : Frame α) (n : α → ℕ) (f : α → ℤ) := X.change (X.putAt n f)

theorem beforeOne (X : Frame α) (n : α → ℕ) (f : α → ℤ) :
    Extends ((X.replaceOne n f).before n) (X.before n) id := by
  refine advanceTo (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ le_rfl) ?_
  intro x _ i hi
  exact Function.update_of_ne (Nat.ne_of_lt hi) _ _

theorem Located.replaced (h : X.Located n r) (f : α → ℤ) :
    (X.replaceOne n f).Located n r :=
  ⟨fun x hx ↦ h.low x ⟨hx.large,hx.room⟩,fun x hx ↦ h.high x ⟨hx.large,hx.room⟩,
    (beforeOne X n f).number h.start⟩

theorem Located.one (h : X.Located n (fun _ ↦ 1)) (h' : (X.before n).Narrow f) :
    Z (X.replaceOne n f).world.env f := by
  have t := h.replaced f
  apply read (t.address (fun _ ↦ by decide)) (t.full.number t.start) h'
  intro x _
  exact Function.update_self ..

theorem saveAgain (h : X.Saves n (fun x ↦ [f x]) t)
    (j : (X.replaceOne n f).Saves n xs r) (hpos : ∀ x, 0 < (xs x).length) :
    X.Saves n xs (fun x ↦ t x+r x) := by
  refine Builds.eq (Builds.seq h j) ?_
  intro x _ i _ _
  change Image.fill (Function.update (X.data x) (n x) (f x)) (n x) (xs x) i =
    (X.data x).fill (n x) (xs x) i
  have hp := hpos x
  cases h' : xs x with
  | nil => simp [h'] at hp
  | cons u us => simp only [Image.fill,Function.update_idem]

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
