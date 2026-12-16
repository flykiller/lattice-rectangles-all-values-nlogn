import Mathlib.Tactic.Ring

/- T06.10. Cost model for the direct loop in Regular.evaluate.
   Each rational complex add or product uses five integer products on
   the fraction fields. Excludes cap propagation, phase setup, binomial
   generation, table access and RAM implementation. No sharing of powers. -/
namespace Rectangles.Analysis.Digits.Fast.RegularCount

def powers : Nat → Nat
  | 0 => 0
  | i+1 => powers i + 1

def innerPrefix (k : Nat) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let z := powers i + powers (k-i) + 2
    let weighted := 1 + 1 + 1
    innerPrefix k i + (z + weighted + 1) + 1

def outer : Nat → Nat
  | 0 => 0
  | k+1 => outer k + innerPrefix k (k+1) + 2

theorem powers_eq (i : Nat) : powers i = i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [powers, ih]

theorem inner_eq (k m : Nat) (hm : m ≤ k+1) :
    innerPrefix k m = m * (k+7) := by
  induction m with
  | zero => simp [innerPrefix]
  | succ m ih =>
    rw [innerPrefix, ih (by omega), powers_eq, powers_eq, Nat.succ_mul]
    omega

theorem count (n : Nat) : 6 * outer n = n * (2*n^2 + 21*n + 31) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [outer, inner_eq n (n+1) (Nat.le_refl _), Nat.mul_add, Nat.mul_add, ih]
    ring

theorem cost128 : 5 * outer 128 = 3785280 := by
  have h := count 128
  change 6 * outer 128 = 4542336 at h
  omega

#print axioms count
#print axioms cost128
end Rectangles.Analysis.Digits.Fast.RegularCount
