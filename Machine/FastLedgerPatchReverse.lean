import FastLedgerPatchTable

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
variable {f g : ℕ → ℕ} {a' : α → ℕ → ℕ}

def reverse (d : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ ↦ d
  | i+1 => Function.update (reverse d f i) (f i) i

theorem upper (h : i ≤ m) (f : ℕ → ℕ) (j : ℕ) : reverse m f i j ≤ m := by
  induction i generalizing j with
  | zero => exact le_rfl
  | succ i ih =>
    rw [reverse]
    by_cases hj : j=f i
    · rw [hj,Function.update_self];omega
    · rw [Function.update_of_ne hj]
      exact ih (by omega) _

theorem missing (h : ∀ i < m, f i ≠ j) : reverse m f m j = m := by
  suffices ∀ i ≤ m, reverse m f i j = m from this _ le_rfl
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih => rw [reverse,Function.update_of_ne (Ne.symm (h _ hi)),ih (by omega)]

theorem present (h : i < m) (hj : f i = j)
    (hu : ∀ k < m, f k = j → k = i) : reverse m f m j = i := by
  suffices ∀ k ≤ m, i < k → reverse m f k j = i from this _ le_rfl h
  intro k hk hl
  induction k with
  | zero => omega
  | succ k ih =>
    rw [reverse]
    by_cases hki : k = i
    · subst k
      rw [hj,Function.update_self]
    rw [Function.update_of_ne (show j ≠ f k from fun e ↦ hki (hu k hk e.symm)),ih (by omega) (by omega)]

def valueAt (m n : ℕ) (a : ℕ → ℕ) (i : ℕ) := row m (reverse n a i)
def result (m n : ℕ) (a : ℕ → ℕ) := (n,valueAt m n a n)
def output := Codec.unsigned.pair code

theorem measured : Measured output := Measured.pair measure _

theorem length (m n : ℕ) (a : ℕ → ℕ) : (output.pack (result m n a)).length = m+m+3 := by
  change (words _ (code.pack (row m (reverse n a n)))).length = _
  rw [words,List.length_cons,List.length_cons,len]

theorem lookup (h : Packed W output (fun x ↦ result (p x) (n x) (a' x)))
    (hi : Num W.env t) (hl : ∀ x, t x < p x) :
    Num W.env (fun x ↦ reverse (n x) (a' x) (n x) (t x)) := by
  have hh : Packed W code (fun x ↦ valueAt (p x) (n x) (a' x) (n x)) := h.split.2
  exact (tabGet (E:=Codec.unsigned) (deflt:=0)
    (f:=fun x (i : Fin (p x)) ↦ reverse (n x) (a' x) (n x) i.val) hh (fun x ↦ ⟨t x,hl x⟩) hi).view

end Patch
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
