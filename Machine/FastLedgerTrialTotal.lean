import FastLedgerTabLength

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
namespace Trial
open Factors
variable {b : α → ℕ} {a' : α → ℕ}

def testsAt (p : ℕ) := count p * arity (p-1)

theorem countBound' (h : k < l) : count k ≤ l := by
  rw [count]
  split <;> omega

theorem totalTests (l : ℕ) : ∑ p ∈ range l, testsAt p ≤ 2*l^2 := by
  let s := (range (l+1)).filter Nat.Prime
  have hc : (∑ p ∈ s, arity (p-1)) ≤ 2*l := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [← Finset.prod_pow_eq_pow_sum,pow_mul]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) (fun p h ↦
      OddAxis.factorCount (mem_filter.mp h).2)).trans (primorial_le_four_pow l)
  have he : ∑ p ∈ range l, testsAt p = ∑ p ∈ (range l).filter Nat.Prime, testsAt p := by
    rw [sum_filter]
    refine sum_congr rfl ?_
    intro p _
    by_cases h : p.Prime
    · rw [ite_eq_left h]
    · rw [ite_eq_right h,testsAt,count,ite_eq_right h,zero_mul]
  rw [he]
  refine le_trans (b:=∑ p ∈ s, l*arity (p-1)) ?_ ?_
  · refine (sum_le_sum (g:=fun p ↦ l*arity (p-1))
      (fun p h ↦ Nat.mul_le_mul_right _ (countBound' (mem_range.mp (mem_filter.mp h).1)))).trans ?_
    exact sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (range_mono (Nat.le_succ l))) (fun _ _ _ ↦ Nat.zero_le _)
  · rw [← Finset.mul_sum]
    exact (Nat.mul_le_mul_left l hc).trans_eq (by ring)
end Trial
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
