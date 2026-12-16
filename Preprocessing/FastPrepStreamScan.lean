import FastPrepStreamWriter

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

variable {deflt : γ}

variable {z : γ} {f' : ℕ → γ → γ}

theorem scanSame (z : γ) (f : ℕ → γ → γ) (hi : i ≤ k) :
    (Line.scan z f k).getD i z = (Line.scan z f i).getD i z := by
  induction k with
  | zero => rw [show i = 0 by omega]
  | succ k ih =>
    by_cases h : i = k+1
    · rw [h]
    rw [Line.scan,Array.getD_eq_getD_getElem?,Array.getElem?_push,Line.scanSize,
      ite_eq_right h,← Array.getD_eq_getD_getElem?]
    exact ih (by omega)

theorem scanZero (z : γ) (f : ℕ → γ → γ) (k : ℕ) :
    (Line.scan z f k).getD 0 z = z := by
  rw [scanSame z f (Nat.zero_le k)]
  rfl

theorem scanNext (z : γ) (f : ℕ → γ → γ) (hi : i+1 ≤ k) :
    (Line.scan z f k).getD (i+1) z = f i ((Line.scan z f k).getD i z) := by
  rw [scanSame z f hi,scanSame z f (Nat.le_of_succ_le hi),Line.scan,
    Array.getD_eq_getD_getElem?,Array.getElem?_push,Line.scanSize,ite_eq_left rfl,Option.getD_some]

theorem SmallItems.ofGet {z : γ}
    (h : ∃ D, ∀ x, 2^32 ≤ W.N x → ∀ i, i < (A x).size →
      ∀ a ∈ e.pack ((A x).getD i z), Width.Small (D*precision (W.N x)) a) :
    SmallItems W e A := by
  obtain ⟨D,d⟩ := h
  refine ⟨D,?_⟩
  intro x hx i hi
  simpa only [getAt hi] using d x hx i hi

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
