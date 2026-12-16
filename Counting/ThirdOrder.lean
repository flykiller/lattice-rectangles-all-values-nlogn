import Residues
noncomputable section
namespace Rectangles.Analysis.Poles
open Finset
open scoped Classical

def poleGcd (p : Pair) := Nat.gcd p.1 (p.1+p.2)
def thirdWeight (w : Bool) (a j : ℕ) : ℂ :=
  if w then (Nat.gcd a j : ℂ)/(2*(a:ℂ)^2*j) else 0
def grouped (K : ℕ) (μ : ℕ → ℝ) (w : Bool) (g : ℕ) :=
  ∑ p ∈ (directions K).filter (fun p => poleGcd p = g),
    scalar μ K w p * thirdWeight w p.1 (p.1+p.2)
def third (K : ℕ) (μ : ℕ → ℝ) (w : Bool) (n : ℕ) :=
  (n:ℂ)^2 * ∑ g ∈ (Ico 1 (2*K)).filter (fun g => g ∣ n), grouped K μ w g

theorem orderThreePair (w : Bool) {a j : ℕ} (ha : 0 < a) (hj : 0 < j) (n : ℕ)
    (F : Finset ℂ) (hs : roots a ⊆ F) :
    (∑ r ∈ F, wave r n * ((n:ℂ)^2/2*p3 w a j r)) =
      (n:ℂ)^2 * (if a.gcd j ∣ n then thirdWeight w a j else 0) := by
  let c : ℂ := if w then 1/((a:ℂ)^2*j) else 0
  have he : F.filter (fun r => r^a = 1 ∧ r^j = 1) = roots (a.gcd j) := by
    rw [← commonRoots ha hj]
    ext r
    rw [mem_filter,mem_inter,← rootMem ha,← rootMem hj]
    exact ⟨And.right,fun h => ⟨hs h.1,h⟩⟩
  have heq (r : ℂ) : wave r n * ((n:ℂ)^2/2*p3 w a j r) =
      if r^a = 1 ∧ r^j = 1 then wave r n * ((n:ℂ)^2/2*c) else 0 := by
    unfold c p3
    split <;> simp
  simp_rw [heq]
  rw [← sum_filter,he,← sum_mul,characterSum (Nat.gcd_pos_of_pos_left j ha)]
  by_cases hd : a.gcd j ∣ n <;> cases w <;> simp [hd,c,thirdWeight]
  ring

theorem orderThree (K : ℕ) (μ : ℕ → ℝ) (w : Bool) (n : ℕ) :
    (∑ r ∈ frequencies K, wave r n * ((n:ℂ)^2/2*collect p3 K μ w r)) = third K μ w n := by
  have hg (p : Pair) (hp : p ∈ directions K) : poleGcd p ∈ Ico 1 (2*K) := by
    simp only [directions,List.mem_toFinset,memPairs] at hp
    have ha : 0 < p.1 := by omega
    exact mem_Ico.mpr ⟨Nat.gcd_pos_of_pos_left _ ha,
      lt_of_le_of_lt (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)) (by omega)⟩
  simp only [collect,mul_sum]
  rw [sum_comm]
  have hs (p : Pair) (hp : p ∈ directions K) :
      (∑ r ∈ frequencies K, wave r n *
        ((n:ℂ)^2/2*(scalar μ K w p * p3 w p.1 (p.1+p.2) r))) =
      (n:ℂ)^2 * (if poleGcd p ∣ n then
        scalar μ K w p * thirdWeight w p.1 (p.1+p.2) else 0) := by
    obtain ⟨ha,hj,hl,_⟩ := included hp
    calc
      _ = scalar μ K w p * ∑ r ∈ frequencies K,
          wave r n * ((n:ℂ)^2/2*p3 w p.1 (p.1+p.2) r) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro r _
        ring
      _ = _ := by
        rw [orderThreePair w ha hj n _ hl,poleGcd]
        split <;> ring
  rw [sum_congr rfl hs,← mul_sum,← sum_fiberwise_of_maps_to hg,third,sum_filter]
  congr 1
  apply sum_congr rfl
  intro g _
  by_cases h : g ∣ n
  · rw [ite_eq_left h,grouped]
    apply sum_congr rfl
    intro p hp
    rw [ite_eq_left (show poleGcd p ∣ n by rw [(mem_filter.mp hp).2]; exact h)]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro p hp
    rw [ite_eq_right (show ¬ poleGcd p ∣ n by rw [(mem_filter.mp hp).2]; exact h)]

def fourierOrder (P : Column) (K : ℕ) (μ : ℕ → ℝ) (w : Bool) (n : ℕ) :=
  ∑ r ∈ frequencies K, wave r n * collect P K μ w r

def exactPoles (K : ℕ) (μ : ℕ → ℝ) (w : Bool) (n : ℕ) :=
  fourierOrder p1 K μ w n + n*fourierOrder p2 K μ w n + third K μ w n

theorem twoOrders (K : ℕ) (μ : ℕ → ℝ) (w : Bool) {n : ℕ} (hn : 0 < n) :
    exactPoles K μ w n = rationalCoeff K μ w n := by
  rw [equation9 K μ w hn,exactPoles,fourierOrder,fourierOrder,← orderThree,poleSum,
    mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  ring

#print axioms twoOrders
end Rectangles.Analysis.Poles
