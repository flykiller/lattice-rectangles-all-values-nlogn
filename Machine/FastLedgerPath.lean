import FastLedgerCounterMap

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
namespace Factors

def after (k : ℕ) : ℕ → ℕ
  | 0 => k
  | i+1 => rest (after k i)
def arity (k : ℕ) := (CRT.bases k).length

theorem afterLe (k i : ℕ) : after k i ≤ k := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (Nat.div_le_self _ _).trans ih

theorem afterPos (h : 0 < k) (i : ℕ) : 0 < after k i := by
  induction i with
  | zero => exact h
  | succ i ih => exact restPos ih

theorem arityZero (hk : k ≤ 1) : arity k = 0 := by
  interval_cases k <;> simp [arity,CRT.bases]

theorem arityPos (k : ℕ) : 0 < arity k ↔ 1 < k := by
  by_cases hk : 1 < k
  · rw [arity,bases hk,List.length_cons];omega
  · rw [arityZero (by omega : k ≤ 1)];omega

theorem suffix (k i : ℕ) : CRT.bases (after k i) = (CRT.bases k).drop i := by
  induction i with
  | zero => simp [after]
  | succ i ih =>
    rw [after,← List.drop_drop,← ih]
    by_cases h : 1 < after k i
    · rw [bases h,List.drop_succ_cons,List.drop_zero]
    · have h₁ := arityZero (show after k i ≤ 1 by omega)
      have h₂ := arityZero ((Nat.div_le_self (after k i) (primary (after k i))).trans
        (show after k i ≤ 1 by omega))
      have ht : CRT.bases (after k i) = [] := List.length_eq_zero_iff.mp h₁
      have hu : CRT.bases (rest (after k i)) = [] := List.length_eq_zero_iff.mp h₂
      rw [hu,ht,List.drop_nil]

theorem active (k i : ℕ) : i < arity k ↔ 1 < after k i := by
  rw [← arityPos,arity,arity,suffix,List.length_drop]
  omega

theorem bound (k : ℕ) : 2^arity k ≤ k+1 := by
  suffices hh : 0 < k → 2^arity k ≤ k by
    by_cases h : 0<k
    · exact (hh h).trans (Nat.le_succ k)
    · rw [arityZero (by omega : k≤1),pow_zero]; omega
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases h : 1 < k
    · have hp : 2 ≤ primary k := (leastPrime k).two_le.trans
        (Nat.le_self_pow (CRT.primePower (leastIn h)).2.1.ne' _)
      rw [arity,bases h,List.length_cons,pow_succ']
      exact (Nat.mul_le_mul hp (ih _ (smallRest h) (restPos hk))).trans_eq (restored k)
    · rw [arityZero (by omega : k≤1),pow_zero];omega

end Factors
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
