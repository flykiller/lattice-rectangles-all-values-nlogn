import FastRegQuery
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Level
variable {N n L i d j : ℕ}

-- All entries are covered, including out-of-range reads returning zero.
theorem scanBound (hl : N.sqrt ≤ 2^L) (hj : j ≤ n) (hd : d ≤ N.sqrt+1) (i : ℕ) :
    (powerRow j d).getD i 0 ≤ d * (2^L)^n := by
  unfold powerRow
  induction d generalizing i with
  | zero => cases i <;> simp [Line.scan, Array.getD_eq_getD_getElem?]
  | succ d ih =>
    have hv := ih (by omega)
    rw [Line.scan, Array.getD_eq_getD_getElem?, Array.getElem?_push]
    split
    · have hp : d^j ≤ (2^L)^n :=
        (Nat.pow_le_pow_left (show d ≤ 2^L by omega) j).trans
          (Nat.pow_le_pow_right (by positivity) hj)
      rw [Nat.succ_mul]
      exact Nat.add_le_add (hv d) hp
    · rw [← Array.getD_eq_getD_getElem?, Nat.succ_mul]
      exact (hv i).trans (Nat.le_add_right _ _)

theorem powerAtBound (hL : 0 < L) (hl : N.sqrt ≤ 2^L) (d i : ℕ) :
    (powerAt (makePowers N n) d i).data ≤ 2^((n+2)*L) := by
  change ((Array.ofFn fun j : Fin (n+1) => powerRow j.val (N.sqrt+1)).getD i #[]).getD (d+1) 0 ≤ _
  rw [Array.getD_eq_getD_getElem? (i := i), Array.getElem?_ofFn]
  split
  · rename_i hi
    have hu := scanBound hl (show i ≤ n by omega) (Nat.le_refl (N.sqrt+1)) (d+1)
    have h : N.sqrt + 1 ≤ 2^(2*L) := by
      rw [two_mul, pow_add]
      have h2 : 2 ≤ 2^L := Nat.le_self_pow (by omega) _
      have := Nat.mul_le_mul_left (2^L) h2
      omega
    refine hu.trans ((Nat.mul_le_mul_right _ h).trans_eq ?_)
    rw [← pow_mul, ← pow_add, Nat.add_mul]
    ring_nf
  · simp [Array.getD_eq_getD_getElem?]

theorem tabBound {f : ℕ → Series.Counted ℕ} {B : ℕ} (h : ∀ i, (f i).data ≤ B)
    (d i : ℕ) : (tabulate f d).data.getD i 0 ≤ B := by
  induction d with
  | zero => simp [tabulate, Array.getD_eq_getD_getElem?]
  | succ d ih =>
    simp only [tabulate, Array.getD_eq_getD_getElem?, Array.getElem?_push]
    split
    · exact h d
    · rwa [← Array.getD_eq_getD_getElem?]

theorem moments (hL : 0 < L) (hl : N.sqrt ≤ 2^L) (d i : ℕ) :
    (takePowers (makePowers N n) d n).data.getD i 0 ≤ 2^((n+2)*L) :=
  tabBound (powerAtBound hL hl d) _ _

theorem momentReads (T : Powers) (d n : ℕ) :
    (takePowers T d n).reads = 2*(n+1) := by
  suffices ∀ m, (tabulate (powerAt T d) m).reads = 2*m from this _
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    change (tabulate (powerAt T d) m).reads + 2 = _
    rw [ih, Nat.mul_succ]

#print axioms moments
#print axioms momentReads
end Rectangles.Analysis.Digits.Fast.RegularCount
