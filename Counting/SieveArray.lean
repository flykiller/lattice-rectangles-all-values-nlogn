import Sieve

namespace Rectangles.FastSieve
open Sieve

structure Meter (α : Type) where
  data : Array α
  ticks : Nat

def strike (p : Nat) : Nat → Meter Bool → Meter Bool
  | 0, s => s
  | k+1, s => strike p k ⟨s.data.setIfInBounds (p*(k+1)) false, s.ticks+1⟩

theorem strikeSpec (p k : Nat) (s : Meter Bool) :
    (strike p k s).data.size = s.data.size ∧
    (strike p k s).ticks = s.ticks+k ∧
    ∀ j, (strike p k s).data.getD j false = true ↔
      s.data.getD j false = true ∧ ∀ t, 0 < t → t ≤ k → p*t ≠ j := by
  induction k generalizing s with
  | zero => simp [strike]; intros; omega
  | succ k ih =>
    rw [strike]
    obtain ⟨a,b,c⟩ := ih ⟨s.data.setIfInBounds (p*(k+1)) false,s.ticks+1⟩
    refine ⟨a.trans Array.size_setIfInBounds,b.trans (by dsimp; omega),fun j => ?_⟩
    rw [c]
    by_cases h : p*(k+1) = j
    · have hnot : ¬ (∀ t, 0 < t → t ≤ k+1 → p*t ≠ j) :=
        fun e => e (k+1) (by omega) (by omega) h
      simp only [hnot,and_false,Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds,h,ite_true]
      split <;> simp
    · simp only [Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds,ite_eq_right h]
      apply and_congr_right
      intro _
      exact ⟨fun e t u v => by
        by_cases ht : t = k+1
        · rwa [ht]
        · exact e t u (by omega),fun e t u v => e t u (by omega)⟩

structure Plan where
  flags : Meter Bool
  rev : List Nat

def test (s : Plan) (p : Nat) := decide (1 < p) && s.flags.data.getD p false

def visit (N p : Nat) (s : Plan) : Plan :=
  let f : Meter Bool := ⟨s.flags.data,s.flags.ticks+1⟩
  if test s p then ⟨strike p (N/p) f,p::s.rev⟩ else ⟨f,s.rev⟩

def plan (N k : Nat) : Plan :=
  k.fold (fun i _ => visit N (i+1)) ⟨⟨Array.replicate (N+1) true,N+1⟩,[]⟩

def passes (k j : Nat) := ∀ d, 1 < d → d ≤ k → ¬ d ∣ j

def visits (N : Nat) (ps : List Nat) := (ps.map (fun p => N/p)).sum

theorem testSpec (s : Plan) (k : Nat)
    (h : s.flags.data.getD (k+1) false = true ↔ passes k (k+1)) :
    test s (k+1) = isPrime (k+1) := by
  apply Bool.eq_iff_iff.mpr
  rw [test,Bool.and_eq_true,decide_eq_true_eq,h,primeSpec]
  constructor
  · rintro ⟨u,v⟩
    refine ⟨u,fun d hd h1 => ?_⟩
    have := Nat.le_of_dvd (by omega : 0 < k+1) hd
    by_cases hl : d ≤ k
    · exact (v d h1 hl hd).elim
    · omega
  · rintro ⟨u,v⟩
    exact ⟨u,fun d h1 hl hd => by have := v d hd h1; omega⟩

theorem passesStep (k j : Nat) :
    passes (k+1) j ↔ passes k j ∧ (1 < k+1 → ¬ (k+1) ∣ j) := by
  constructor
  · exact fun h => ⟨fun d hd hl => h d hd (by omega),fun ht => h _ ht (by omega)⟩
  · rintro ⟨h,g⟩ d hd hl
    by_cases he : d = k+1
    · subst d; exact g hd
    · exact h d hd (by omega)

theorem planSpec (N k : Nat) (hk : k ≤ N) :
    (plan N k).flags.data.size = N+1 ∧
    (plan N k).rev = (primes k).reverse ∧
    (plan N k).flags.ticks = N+1+k+visits N (plan N k).rev ∧
    ∀ j, 0 < j → j ≤ N →
      ((plan N k).flags.data.getD j false = true ↔ passes k j) := by
  induction k with
  | zero =>
    refine ⟨Array.size_replicate,rfl,rfl,fun j _ hj => ?_⟩
    simp [plan,Array.getD_eq_getD_getElem?,show j < N+1 by omega,passes]; intros; omega
  | succ k ih =>
    obtain ⟨a,b,c,d⟩ := ih (by omega)
    have ht := testSpec (plan N k) k (d _ (by omega) hk)
    have step : plan N (k+1) = visit N (k+1) (plan N k) := by rw [plan,Nat.fold_succ]; rfl
    have pp : primes (k+1) = primes k ++ (if isPrime (k+1) then [k+1] else []) := by
      unfold primes; rw [List.range_succ,List.filter_append,List.filter_cons,List.filter_nil]
    rw [step,visit,ht,pp]
    cases he : isPrime (k+1) with
    | false =>
      simp only [Bool.false_eq_true,ite_false,List.append_nil]
      refine ⟨a,b,by omega,fun j hj hN => ?_⟩
      rw [d j hj hN,passesStep]
      refine ⟨fun h => ⟨h,fun hu hd => ?_⟩,And.left⟩
      have hf : test (plan N k) (k+1) = true := by
        rw [test,Bool.and_eq_true,decide_eq_true_eq,d _ (by omega) hk]
        exact ⟨hu,fun q hq hqk hv => h q hq hqk (Nat.dvd_trans hv hd)⟩
      simp [ht,he] at hf
    | true =>
      simp only [ite_true,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]
      obtain ⟨e,f,g⟩ := strikeSpec (k+1) (N/(k+1)) ⟨(plan N k).flags.data,(plan N k).flags.ticks+1⟩
      refine ⟨e.trans a,by rw [b],?_,fun j hj hN => ?_⟩
      · rw [f]
        simp only [visits,List.map_cons,List.sum_cons] at c ⊢
        omega
      rw [g,d j hj hN,passesStep]
      apply and_congr_right
      intro _
      have hp := ((primeSpec _).mp he).1
      constructor
      · rintro h _ ⟨t,rfl⟩
        have ht' : 0 < t := Nat.pos_of_mul_pos_left hj
        exact h t ht' ((Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [Nat.mul_comm])) rfl
      · exact fun h t _ _ eq => h hp ⟨t,eq.symm⟩

end Rectangles.FastSieve
