import FastLedgerTrialChoice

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

theorem tabLength (E : Codec γ) (f : Fin k → γ) (cost : ℕ → ℕ)
    (h : ∀ i : Fin k, (E.pack (f i)).length = cost i.val) :
    (E.arrayWords (Array.ofFn f)).length = k + (∑ i ∈ range k, cost i) + 1 := by
  let A := Array.ofFn f
  have hoff (i : ℕ) (hi : i ≤ k) : E.offset A i = ∑ j ∈ range i, cost j := by
    induction i with
    | zero => simp [Codec.offset]
    | succ i ih =>
      have he : i < A.size := by rw [show A.size = k from Array.size_ofFn];exact hi
      rw [Image.offsetNext E he,ih (by omega),sum_range_succ]
      simp only [A,Array.getElem_ofFn,h]
  rw [Codec.arrayLength,← Image.offsetEnd,Array.size_ofFn,hoff k le_rfl]

theorem amountEq (k : ℕ) (cost : ℕ → ℕ) :
    amount k cost = (∑ i ∈ range k, cost i)+k*3+1 := by
  rw [amount,sum_add_distrib,sum_const,card_range,smul_eq_mul]
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
