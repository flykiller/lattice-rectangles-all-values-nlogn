import FastPrepOneRead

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

namespace OneLoop
variable {b : α → ℕ} {S : α → ℕ → ℤ}

structure Machine (W : World α) (d : α → ℕ) (S : α → ℕ → ℤ) : Prop where
  start : Z W.env (fun x ↦ S x 0)
  small : ∃ D, ∀ x, 2^32 ≤ W.N x → ∀ i ≤ d x, Width.Small (D*precision (W.N x)) (S x i)
  test : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
    (∀ y, i y ≤ d (q y)) → Z U.env (fun y ↦ S (q y) (i y)) →
      Z U.env (fun y ↦ if i y < d (q y) then 1 else 0)
  next : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
    (∀ y, i y < d (q y)) → Z U.env (fun y ↦ S (q y) (i y)) →
      Z U.env (fun y ↦ S (q y) (i y+1))

theorem Machine.extend (h : Machine W d S) (v : Extends U W q) :
    Machine U (fun y ↦ d (q y)) (fun y ↦ S (q y)) := by
  obtain ⟨D,s⟩ := h.small
  exact ⟨v.scalar h.start,⟨D,fun y ↦ by rw [v.size]; exact s _⟩,
    fun u ↦ h.test (u.trans v),fun u ↦ h.next (u.trans v)⟩

theorem Machine.read (h : Machine (X.before n) d S) (l : X.Located n (fun _ ↦ 1))
    (hb : ∀ y : Step b, y.2.val ≤ d y.1) :
    Z (board X n b S).world.env (value S b) := by
  obtain ⟨D,s⟩ := h.small
  apply readCell l
  exact ⟨D,fun y hy ↦ s y.1 hy _ (hb y)⟩

def time (d : ℕ) := 1+(2*d+1)

theorem Machine.save (h : Machine (X.before n) d S) (l : X.Located n (fun _ ↦ 1)) :
    X.Saves n (fun x ↦ [S x (d x)]) (fun x ↦ time (d x)) := by
  let Z := X.replaceOne n (fun x ↦ S x 0)
  have check : Z.CanTest d (trace X n S) :=
    h.test (i := fun y : Step (fun x ↦ d x+1) ↦ y.2.val) (priorFull l (fun x ↦ d x+1) S)
      (fun y ↦ Nat.le_of_lt_succ y.2.isLt)
      (h.read l (fun y ↦ Nat.le_of_lt_succ y.2.isLt))
  have g := h.next (i := fun y : Step d ↦ y.2.val) (priorFull l d S)
    (fun y ↦ y.2.isLt) (h.read l (fun y ↦ y.2.isLt.le))
  have u := loopFixed (S := trace X n S) (t := fun _ ↦ 1)
    (fun _ ↦ rfl) check (changeCell l g)
  exact Builds.seq (l.single h.start) u

theorem Machine.writer (h : Machine W d S) :
    Writer W (fun x ↦ [S x (d x)]) (fun x ↦ time (d x)) :=
  ⟨Num.const 1,fun v l ↦ (h.extend v).save l⟩

theorem Machine.narrow (h : Machine W d S) : W.Narrow (fun x ↦ S x (d x)) := by
  obtain ⟨D,s⟩ := h.small
  exact ⟨D,fun x hx ↦ s x hx _ le_rfl⟩

end OneLoop
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
