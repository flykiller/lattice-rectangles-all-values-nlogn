import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Rectangles.Counts
open Finset Real

def tau (k : ℕ) : ℕ := k.divisors.card
abbrev Entry := (_k : ℕ) × (ℕ × ℕ)
abbrev Factor := (_p : ℕ × ℕ × ℕ) × ℕ
def entries (n : ℕ) : Finset Entry :=
  (range (n+1)).sigma fun k => k.divisors ×ˢ k.divisors
def triples (n : ℕ) := Icc 1 n ×ˢ (Icc 1 n ×ˢ Icc 1 n)
def mult (p : ℕ × ℕ × ℕ) := p.1*p.2.1*p.2.2
def factors (n : ℕ) : Finset Factor :=
  (triples n).sigma fun p => Icc 1 (n/mult p)
def code (x : Entry) : Factor :=
  let d := x.2.1
  let e := x.2.2
  let g := Nat.gcd d e
  ⟨(g,d/g,e/g),x.1 / Nat.lcm d e⟩
def decode (y : Factor) : Entry :=
  ⟨mult y.1*y.2,y.1.1*y.1.2.1,y.1.1*y.1.2.2⟩

theorem productLcm (d e : ℕ) (hd : 0 < d) :
    mult (Nat.gcd d e,d/Nat.gcd d e,e/Nat.gcd d e) = Nat.lcm d e := by
  let g := Nat.gcd d e
  have hp := Nat.gcd_pos_of_pos_left e hd
  change g * (d/g) * (e/g) = _
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)]
  apply Nat.eq_of_mul_eq_mul_left hp
  rw [Nat.gcd_mul_lcm,Nat.mul_left_comm,Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)]

theorem entryFacts {n : ℕ} (x : Entry) (hx : x ∈ entries n) :
    code x ∈ factors n ∧ decode (code x) = x := by
  rcases x with ⟨k,d,e⟩
  simp only [entries,mem_sigma,mem_range,mem_product] at hx
  obtain ⟨hk,hd,he⟩ := hx
  have dp := Nat.pos_of_mem_divisors hd
  have ep := Nat.pos_of_mem_divisors he
  obtain ⟨dd,kn⟩ := Nat.mem_divisors.mp hd
  have ed := (Nat.mem_divisors.mp he).1
  have kp := Nat.pos_of_ne_zero kn
  have dn := Nat.le_of_dvd kp dd
  have en := Nat.le_of_dvd kp ed
  have gd := Nat.gcd_dvd_left d e
  have ge := Nat.gcd_dvd_right d e
  have gp := Nat.gcd_pos_of_pos_left e dp
  have gd' := Nat.le_of_dvd dp gd
  have ge' := Nat.le_of_dvd ep ge
  have ld := Nat.lcm_dvd dd ed
  have lp := Nat.lcm_pos dp ep
  have hdiv := Nat.mul_div_cancel' ld
  simp only [factors,code,decode,mem_sigma,triples,mem_product,mem_Icc,
    productLcm d e dp,Nat.mul_div_cancel' gd,Nat.mul_div_cancel' ge,hdiv]
  have dg := Nat.div_pos gd' gp
  have eg := Nat.div_pos ge' gp
  have kg := Nat.div_pos (Nat.le_of_dvd kp ld) lp
  have dg1 := Nat.div_le_self d (d.gcd e)
  have eg1 := Nat.div_le_self e (d.gcd e)
  have : k / d.lcm e ≤ n / d.lcm e := Nat.div_le_div_right (by omega)
  exact ⟨⟨⟨⟨gp,by omega⟩,⟨dg,by omega⟩,eg,by omega⟩,kg,this⟩,trivial⟩

theorem squareCount (n : ℕ) :
    ∑ k ∈ range (n+1), tau k ^ 2 ≤ ∑ p ∈ triples n, n / mult p := by
  have hc : (entries n).card ≤ (factors n).card := by
    refine card_le_card_of_injOn code (fun x hx => (entryFacts x hx).1) ?_
    intro x hx y hy he
    exact (entryFacts x hx).2.symm.trans ((congrArg decode he).trans (entryFacts y hy).2)
  simpa only [entries,factors,card_sigma,card_product,Nat.card_Icc,
    Nat.add_sub_cancel,tau,sq] using hc

def H (n : ℕ) : ℝ := ∑ d ∈ Icc 1 n, (d : ℝ)⁻¹

theorem tripleBound (n : ℕ) :
    ∑ p ∈ triples n, ((n/mult p : ℕ) : ℝ) ≤ (n : ℝ) * H n ^ 3 := by
  calc
    _ ≤ ∑ p ∈ triples n, (n : ℝ) / mult p := sum_le_sum fun _ _ => Nat.cast_div_le
    _ = _ := by
      unfold H triples mult
      rw [sum_product,show (∑ d ∈ Icc 1 n, (d : ℝ)⁻¹)^3 =
         (∑ d ∈ Icc 1 n, (d : ℝ)⁻¹) *
         ((∑ d ∈ Icc 1 n, (d : ℝ)⁻¹)*(∑ d ∈ Icc 1 n, (d : ℝ)⁻¹)) by ring]
      simp only [sum_product,Nat.cast_mul,div_eq_mul_inv,mul_inv,← mul_assoc,← mul_sum,← sum_mul]

theorem harmonicBound {n : ℕ} (hn : 0 < n) :
    H n ≤ 2 * log (2*(n : ℝ)) := by
  have h := harmonic_le_one_add_log n
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  have hln := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  unfold H
  rw [log_mul (by norm_num) (by positivity)]
  linarith [log_two_gt_d9]

theorem tauMoment (n : ℕ) :
    (∑ k ∈ range (n+1), (tau k : ℝ)^2) ≤ 8*n*log (2*(n : ℝ))^3 := by
  by_cases hn : n = 0
  · simp [hn,tau]
  have h : (∑ k ∈ range (n+1), (tau k : ℝ)^2) ≤
      ∑ p ∈ triples n, ((n/mult p : ℕ) : ℝ) := by exact_mod_cast squareCount n
  refine (h.trans (tripleBound n)).trans ?_
  have h0 : 0 ≤ H n := by unfold H; positivity
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (harmonicBound (Nat.pos_of_ne_zero hn)) 3)
    (Nat.cast_nonneg n)).trans_eq (by ring)

theorem additiveMoment (n : ℕ) :
    (∑ k ∈ range (n+1), (tau k : ℝ) * tau (n-k)) ≤ 8*n*log (2*(n : ℝ))^3 := by
  have he : (∑ k ∈ range (n+1), (tau (n-k) : ℝ)^2) =
      ∑ k ∈ range (n+1), (tau k : ℝ)^2 := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect (fun j => (tau j : ℝ)^2) (n+1)
  have h : (∑ k ∈ range (n+1), 2*((tau k : ℝ) * tau (n-k))) ≤
      ∑ k ∈ range (n+1), ((tau k : ℝ)^2 + (tau (n-k) : ℝ)^2) := by
    apply sum_le_sum
    intro k _
    nlinarith [sq_nonneg ((tau k : ℝ) - tau (n-k))]
  rw [← mul_sum,sum_add_distrib,he] at h
  linarith [tauMoment n]

#print axioms additiveMoment
end Rectangles.Counts
