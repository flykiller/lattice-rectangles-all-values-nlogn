import FastPrepEmitPair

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

variable {δ : Type} {d : Codec δ} {a' : α → γ} {b' : α → δ} {deflt : γ}

namespace Emits
theorem tabulate {f' : (x : α) → Fin (n x) → γ}
    (h : Measured e) (s : Num W.env n)
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (hi : ∀ y, i y < n (q y)) →
      Emits U (fun y ↦ e.pack (f' (q y) ⟨i y,hi y⟩)) (fun y ↦ t (q y))) :
    Emits W (fun x ↦ e.arrayWords (Array.ofFn (f' x))) (fun x ↦ (t x+3)*n x+1) := by
  let A := fun x ↦ Array.ofFn (f' x)
  have hs : Num W.env (countOf A) := s.eq (by intro; simp only [A,countOf,Array.size_ofFn])
  apply Emits.bound (t := fun x ↦ (t x+3)*(A x).size+1)
  · apply regular h hs
    intro β U q i v hi hl
    have hu : ∀ y, i y < n (q y) := fun y ↦ by simpa only [A,Array.size_ofFn] using hl y
    apply (step v hi hu).eq
    intro y
    simp only [A,Array.getElem_ofFn]
  · intro x _
    rw [show (A x).size = n x from Array.size_ofFn]

theorem axis {f' : α → ℤ → γ} (h : Measured e) (hs : Num W.env n)
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℤ}, Extends U W q →
      Z U.env i → (∀ y, i y ∈ axisZ (n (q y))) →
      Emits U (fun y ↦ e.pack (f' (q y) (i y))) (fun y ↦ t (q y))) :
    Emits W (fun x ↦ e.arrayWords (axisStore (n x) (f' x)))
      (fun x ↦ arrTime (axisCount (n x)) (t x)) := by
  apply tabulate (f' := fun x j ↦ f' x ((j.val:ℤ)-n x)) h (axisNum hs)
  intro β U q i v hi ht
  apply step v (hi.val.sub (v.number hs).val)
  intro y
  have g : i y < 2*n (q y)+1 := ht y
  rw [axisZ,Finset.mem_Icc]
  constructor <;> omega

theorem onLarge (h : Emits (big W) (fun x ↦ xs x.val) (fun x ↦ t x.val)) :
    Emits W xs t := by
  constructor
  intro β Y q p v l b
  let C := fun y ↦ 2^32 ≤ W.N (q y)
  let q' : Subtype C → Large W := fun y ↦ ⟨q y.val,y.property⟩
  have ext : Extends ((Y.pull (@Subtype.val β C)).before (fun y ↦ p y.val)) (Y.before p)
      Subtype.val :=
    advanceTo (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ le_rfl) (fun _ _ _ _ ↦ rfl)
  apply Builds.restrict (C := C) (fun y hy ↦ hy.large.trans (v.size y).le)
  exact h.put (q := q') ⟨fun y ↦ v.size y.val,fun a ↦ v.use (ext.use a)⟩ (l.pull _)
    (b.move ext.size)

end Emits
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
