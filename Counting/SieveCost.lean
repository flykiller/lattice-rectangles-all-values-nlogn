import SieveArray
import Certified
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Algebra.BigOperators.Associated

namespace Rectangles.FastSieve
open Finset Sieve Analysis

def weight (N p : ℕ) := if isPrime p then N/p else 0

theorem reverseSum (N k : ℕ) :
    visits N (primes k).reverse = ∑ p ∈ range (k+1), weight N p := by
  induction k with
  | zero => rw [sum_range_succ,sum_range_zero,zero_add]; rfl
  | succ k ih =>
    have pp : primes (k+1) = primes k ++ (if isPrime (k+1) then [k+1] else []) := by
      unfold primes; rw [List.range_succ,List.filter_append,List.filter_cons,List.filter_nil]
    rw [sum_range_succ,← ih,pp,List.reverse_append]
    cases he : isPrime (k+1) <;> simp [visits,weight,he,add_comm]

def band (k : ℕ) := (Ico (2^k+1) (2^(k+1)+1)).filter (fun p : ℕ => isPrime p)

theorem bandSize (k : ℕ) : k * (band k).card ≤ 2^k+2^k := by
  let m := 2^k
  have spec (p) (hp : p ∈ band k) : m < p ∧ p ≤ m+m ∧ Nat.Prime p := by
    obtain ⟨hl,hr⟩ := mem_Ico.mp (mem_filter.mp hp).1
    rw [pow_succ] at hr
    obtain ⟨a,b⟩ := (primeSpec p).mp (mem_filter.mp hp).2
    exact ⟨hl,by dsimp [m]; omega,Nat.prime_def_lt'.mpr
      ⟨a,fun d hd lt dvd => (ne_of_lt lt) (b d dvd hd)⟩⟩
  have dv : (∏ p ∈ band k, p) ∣ (m+m).choose m :=
    prod_primes_dvd _ (fun p h => (spec p h).2.2.prime) (fun p h =>
      (spec p h).2.2.dvd_choose_add (spec p h).1 (spec p h).1 (spec p h).2.1)
  have hm : 0 < m := pow_pos (by decide) _
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _p ∈ band k, m := by rw [pow_mul,prod_const]
    _ ≤ ∏ p ∈ band k, p := Finset.prod_le_prod (fun p h => (spec p h).1.le)
    _ ≤ (m+m).choose m := Nat.le_of_dvd (Nat.choose_pos (by omega)) dv
    _ ≤ 2^(m+m) := Nat.choose_le_two_pow _ _

theorem bandWork (N k : ℕ) (hk : 0 < k) :
    ∑ p ∈ Ico (2^k+1) (2^(k+1)+1), weight N p ≤ (2*N)/k := by
  unfold weight
  rw [← sum_filter]
  change ∑ p ∈ band k, N/p ≤ _
  have hm : 0 < 2^k := pow_pos (by decide) _
  have hs : ∑ p ∈ band k, N/p ≤ (band k).card * (N/2^k) :=
    sum_le_card_nsmul _ _ _ (fun p h => Nat.div_le_div_left
      (le_trans (Nat.le_succ _) (mem_Ico.mp (mem_filter.mp h).1).1) hm)
  apply (Nat.le_div_iff_mul_le hk).mpr
  calc
    _ ≤ (band k).card*(N/2^k)*k := Nat.mul_le_mul_right _ hs
    _ = (k*(band k).card)*(N/2^k) := by ring
    _ ≤ (2^k+2^k)*(N/2^k) := Nat.mul_le_mul_right _ (bandSize k)
    _ ≤ 2*N := by rw [add_mul]; have := Nat.mul_div_le N (2^k); omega

theorem throughPower (N k : ℕ) :
    ∑ p ∈ range (2^(k+1)+1), weight N p ≤ N + ∑ j ∈ Ico 1 (k+1), (2*N)/j := by
  induction k with
  | zero =>
    change ∑ p ∈ range 3, weight N p ≤ _
    have h : weight N 2 ≤ N := by unfold weight; split <;> omega
    simpa [sum_range_succ,show weight N 0 = 0 by rfl,show weight N 1 = 0 by rfl] using h
  | succ k ih =>
    have hu : 2^(k+1)+1 ≤ 2^(k+1+1)+1 := by rw [pow_succ 2 (k+1)]; omega
    rw [← sum_range_add_sum_Ico _ hu, ← sum_Ico_consecutive _ (by omega : 1 ≤ k+1)
      (Nat.le_succ _), Nat.Ico_succ_singleton, sum_singleton, ← add_assoc]
    exact Nat.add_le_add ih (bandWork _ _ (by omega))

theorem dyadicSum (M t : ℕ) :
    ∑ j ∈ Ico 1 (2^t+1), M/j ≤ (t+1)*M := by
  induction t with
  | zero => simp [Nat.Ico_succ_singleton]
  | succ t ih =>
    have a : 0 < 2^t := pow_pos (by decide) _
    have b : 2^t+1 ≤ 2^(t+1)+1 := by rw [pow_succ]; omega
    rw [← sum_Ico_consecutive _ (by omega : 1 ≤ 2^t+1) b, Nat.succ_mul (t+1)]
    refine Nat.add_le_add ih ?_
    have h := sum_le_card_nsmul (Ico (2^t+1) (2^(t+1)+1)) (fun j => M/j) (M/2^t)
      (fun j hj => Nat.div_le_div_left (le_trans (Nat.le_succ _) (mem_Ico.mp hj).1) a)
    rw [Nat.card_Ico,show 2^(t+1)+1-(2^t+1)=2^t by rw [pow_succ]; omega,smul_eq_mul] at h
    exact h.trans (Nat.mul_div_le _ _)

def levels (N : ℕ) := Nat.clog 2 (precision N)

theorem visitsBound (N : ℕ) :
    visits N (plan N N).rev ≤ N+(levels N+1)*(2*N) := by
  rw [(planSpec N N le_rfl).2.1,reverseSum]
  have h : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide) _
  have u : precision N ≤ 2^levels N := Nat.le_pow_clog (by decide) _
  refine le_trans (sum_le_sum_of_subset (range_mono (show N+1 ≤ 2^(precision N+1)+1 by
    rw [pow_succ]; omega))) ((throughPower N _).trans (Nat.add_le_add_left ?_ _))
  refine le_trans (sum_le_sum_of_subset ?_) (dyadicSum (2*N) (levels N))
  intro i hi
  rw [mem_Ico] at hi ⊢
  omega

end Rectangles.FastSieve
