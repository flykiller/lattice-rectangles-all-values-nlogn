import FastCanopyPairs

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
namespace Canopy
open Ledger Ledger.Strand Safe
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}

variable {ι : Type} {E : α → ι → ℤ} {I J : α → ℕ}

theorem binomial (hi : Num E I) (k : ℕ) : Num E (fun x ↦ (I x).choose k) := by
  induction k with
  | zero => exact (Num.const 1).eq (fun x ↦ by simp)
  | succ k ih =>
    refine ((ih.mul (hi.sub (Num.const k))).div (Num.const (k+1))).eq ?_
    intro x
    rw [← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (Nat.succ_pos k)]

theorem selectNum {f : α → ℕ → ℕ} (hj : Num E J) (hl : ∀ x, J x ≤ k)
    (h : ∀ i, Num E (fun x ↦ f x i)) : Num E (fun x ↦ f x (J x)) := by
  suffices ∀ r : ℕ, Num E (fun x ↦ f x (min (J x) r)) from
    (this k).eq (fun x ↦ by rw [min_eq_left (hl x)])
  intro r
  induction r with
  | zero => simpa only [Nat.min_zero] using h 0
  | succ r ih =>
    refine (Num.select (hj.val.lt (Num.const (r+1)).val) ih (h (r+1))).eq ?_
    intro x
    split <;> congr 1 <;> omega

theorem selectVec {f : α → ℕ → VecZ} (hj : Num E J) (hl : ∀ x, J x ≤ k)
    (h : ∀ i, V E (fun x ↦ f x i)) : V E (fun x ↦ f x (J x)) := by
  suffices ∀ r : ℕ, V E (fun x ↦ f x (min (J x) r)) from
    (this k).eq (fun x ↦ by rw [min_eq_left (hl x)])
  intro r
  induction r with
  | zero => simpa only [Nat.min_zero] using h 0
  | succ r ih =>
    refine (V.select (hj.val.lt (Num.const (r+1)).val) ih (h (r+1))).eq ?_
    intro x
    split <;> congr 1 <;> omega

theorem multiplierAt (hi : Num E I) (hj : Num E J) (hl : ∀ x, J x ≤ k) (b : Bool) :
    Num E (fun x ↦ Panel.multiplier b (I x) (J x)) := by
  have ht := selectNum (f:=fun x r ↦ (I x).choose r) hj hl (binomial hi)
  have he : Num E (fun x ↦ Panel.factor b (I x)) := by
    cases b
    · exact Num.const 1
    · exact hi
  exact he.mul ht
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
