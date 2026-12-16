import FastLedgerWindowsSeed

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
namespace Windows
open Strand
variable {b H I J : α → ℕ} {a' b' d' e' r l : ℕ}
open Cook.Weights WindowDigits

theorem gather {f : α → ℕ → ℤ} (hn : Num W.env n) (hu : Num W.env t)
    (bound : ∀ x, ∀ i < n x, 0 ≤ f x i ∧ f x i ≤ (t x:ℤ))
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y < n (q y)) → Z U.env (fun y ↦ f (q y) (i y))) :
    Issued W (fun x ↦ Codec.signed.pack (∑ i ∈ range (n x), f x i)) (fun x ↦ 2*n x+3) := by
  let S := fun x j ↦ ∑ i ∈ range j, f x i
  have pos (x : α) (j : ℕ) (hj : j ≤ n x) : 0 ≤ S x j :=
    sum_nonneg (fun i hi ↦ (bound x i ((mem_range.mp hi).trans_le hj)).1)
  have short (x : α) (j : ℕ) (hj : j ≤ n x) : (S x j).toNat < n x*t x+1 := by
    have hg : S x j ≤ ∑ _ ∈ range j, (t x:ℤ) :=
      sum_le_sum (fun i hi ↦ (bound x i ((mem_range.mp hi).trans_le hj)).2)
    rw [sum_const,card_range,nsmul_eq_mul] at hg
    have hh : S x j ≤ ((n x*t x:ℕ):ℤ) := hg.trans (by exact_mod_cast Nat.mul_le_mul_right (t x) hj)
    omega
  have hz : Num W.env (fun x ↦ (S x 0).toNat) := (Num.const 0).eq (by simp [S])
  have hh := Group.Counter.fixed ((hn.mul hu).add (Num.const 1)) hn
    (S:=fun x j ↦ (S x j).toNat) short hz
  have hg := hh (by
    intro β U q i v hl hi hprev
    apply (hprev.val.add (step v hi hl)).toNat.eq
    intro y
    rw [Int.toNat_of_nonneg (pos (q y) (i y) (hl y).le)]
    simp only [S,sum_range_succ])
  apply hg.output.eq
  intro x
  exact congrArg (fun z : ℤ ↦ [z]) (Int.toNat_of_nonneg (pos x (n x) le_rfl))

end Windows
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
