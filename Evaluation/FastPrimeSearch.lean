import FastCRT
import FastPlan
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.LucasPrimality
namespace Rectangles.Analysis.Digits.Fast.Machine.OddAxis
open Poles Blue Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable {p : ℕ}

-- res:transform, 1939-1946. Count one modular power for each distinct
-- prime factor of p-1 on each visited candidate.
def passes (qs : List ℕ) (u : U p) : Bool :=
  (qs.map fun q => decide (u ^ ((p-1)/q) ≠ 1)).all id

def scan (qs : List ℕ) : List (U p) → U p × ℕ
  | [] => (1,0)
  | u :: us =>
    if passes qs u then (u,qs.length)
    else
      let v := scan qs us
      (v.1,qs.length+v.2)

def search (p : ℕ) := scan (CRT.bases (p-1)) (unitList p)

theorem scanned (qs : List ℕ) (l : List (U p)) :
    (scan qs l).2 ≤ l.length * qs.length ∧
    ((∃ u ∈ l, passes qs u = true) → passes qs (scan qs l).1 = true) := by
  induction l with
  | nil => simp [scan]
  | cons u us ih =>
    rw [scan,List.length_cons,add_mul,one_mul]
    split
    · rename_i h
      exact ⟨by simp,fun _ => h⟩
    · rename_i h
      constructor
      · change qs.length + (scan qs us).2 ≤ _
        have := ih.1
        omega
      · rintro ⟨v,hv,hp⟩
        exact ih.2 ⟨v,(List.mem_cons.mp hv).resolve_left (by rintro rfl; contradiction),hp⟩

theorem passesIff (hp : Nat.Prime p) (u : U p) :
    passes (CRT.bases (p-1)) u = true ↔ orderOf u = p-1 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hh : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  simp only [passes,List.all_map,List.all_eq_true,Function.comp_apply,id_eq,decide_eq_true_eq,CRT.memBase,Nat.mem_primeFactors]
  constructor
  · intro h
    apply orderOf_eq_of_pow_and_pow_div_prime
    · rw [← (Nat.prime_iff_card_units p).mp hp]
      exact pow_card_eq_one
    · exact fun q hq hd => h q ⟨hq,hd,hh.ne'⟩
  · intro ho q hq
    have hl := Nat.div_lt_self hh hq.1.one_lt
    have hm := Nat.div_pos (Nat.le_of_dvd hh hq.2.1) hq.1.pos
    rw [Ne,← orderOf_dvd_iff_pow_eq_one,ho]
    exact fun hd => (not_le_of_gt hl) (Nat.le_of_dvd hm hd)

theorem searchOrder (hp : Nat.Prime p) : orderOf (search p).1 = p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := U p)
  apply (passesIff hp _).mp
  apply (scanned _ _).2
  refine ⟨g,unitAll hp.pos g,(passesIff hp _).mpr ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hg,Nat.card_eq_fintype_card]
  exact (Nat.prime_iff_card_units p).mp hp

theorem factorCount (hp : Nat.Prime p) : 2^(CRT.bases (p-1)).length ≤ p := by
  have h := CRT.product (Nat.sub_pos_of_lt hp.one_lt)
  let s := (CRT.bases (p-1)).toFinset
  have hc : s.card = (CRT.bases (p-1)).length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  rw [← hc,← Finset.prod_const]
  refine le_trans (b := ∏ q ∈ s, CRT.power (p-1) q) ?_ ?_
  · apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    intro q hq
    obtain ⟨h₁,h₂,_⟩ := CRT.primePower (List.mem_toFinset.mp hq)
    exact h₁.two_le.trans (Nat.le_self_pow h₂.ne' _)
  · rw [show (∏ q ∈ s, CRT.power (p-1) q) = (CRT.moduli (p-1)).prod from
      List.prod_toFinset _ (List.nodup_dedup _),h]
    omega

-- One search per prime, including the worst case of visiting every unit.
-- Product of the distinct factors gives a bound without a prime-counting oracle.
theorem allSearches (X : ℕ) :
    ∑ p ∈ (range (X+1)).filter Nat.Prime, (search p).2 ≤ 2*X^2 := by
  let s := (range (X+1)).filter Nat.Prime
  have hc : (∑ p ∈ s, (CRT.bases (p-1)).length) ≤ 2*X := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [← Finset.prod_pow_eq_pow_sum, pow_mul]
    exact (Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p h =>
      factorCount (mem_filter.mp h).2)).trans (primorial_le_four_pow X)
  calc
    _ ≤ ∑ p ∈ s, X * (CRT.bases (p-1)).length := by
      apply sum_le_sum
      intro p h
      obtain ⟨hx,hp⟩ := mem_filter.mp h
      let : NeZero p := ⟨hp.ne_zero⟩
      have hl : (unitList p).length = p-1 := by
        rw [← List.toFinset_card_of_nodup (unitNodup _),unitsEq hp.pos,units,dite_eq_left hp.pos,
          card_univ,(Nat.prime_iff_card_units p).mp hp]
      apply (scanned _ _).1.trans
      apply Nat.mul_le_mul_right
      rw [hl]
      have := mem_range.mp hx
      omega
    _ ≤ 2*X^2 := by
      rw [← Finset.mul_sum]
      exact (Nat.mul_le_mul_left X hc).trans_eq (by ring)
end Rectangles.Analysis.Digits.Fast.Machine.OddAxis
