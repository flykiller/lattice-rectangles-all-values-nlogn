import Certified
import DivisorBound

noncomputable section
namespace Rectangles.Counts
open Real Finset

def shapes (n : ℕ) :=
  ((pairs n).toFinset ×ˢ (pairs n).toFinset).filter (fun t => m t.1 t.2 = n)

def dsplit (n : ℕ) : Finset Entry :=
  (range (n+1)).sigma fun k => k.divisors ×ˢ (n-k).divisors

def enc (t : Pair × Pair) : Entry := ⟨t.1.1*t.2.1, t.1.1, t.1.2⟩
def unc (n : ℕ) (x : Entry) : Pair × Pair := (x.2, x.1/x.2.1, (n-x.1)/x.2.2)

theorem encFacts {n : ℕ} (t : Pair × Pair) (ht : t ∈ shapes n) :
    enc t ∈ dsplit n ∧ unc n (enc t) = t := by
  rcases t with ⟨⟨a,b⟩,x,y⟩
  obtain ⟨hp, heq⟩ := Finset.mem_filter.mp ht
  obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
  have ha₁ := (memPairs _ _).mp (List.mem_toFinset.mp hp₁)
  have hx₁ := (memPairs _ _).mp (List.mem_toFinset.mp hp₂)
  dsimp only [m] at heq
  dsimp only at ha₁ hx₁
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hx : 0 < x := by omega
  have hy : 0 < y := by omega
  have he : n-a*x = b*y := by omega
  simp only [dsplit,enc,unc,mem_sigma,mem_range,mem_product,Nat.mem_divisors,he,
    Nat.mul_div_cancel_left _ ha,Nat.mul_div_cancel_left _ hb]
  exact ⟨⟨by omega,⟨Nat.dvd_mul_right _ _, (Nat.mul_pos ha hx).ne'⟩,
    Nat.dvd_mul_right _ _, (Nat.mul_pos hb hy).ne'⟩,trivial⟩

theorem shapeBound (n : ℕ) :
    ((shapes n).card : ℝ) ≤ 8*n*log (2*(n : ℝ))^3 := by
  have hc : (shapes n).card ≤ (dsplit n).card := by
    refine card_le_card_of_injOn enc (fun x hx => (encFacts x hx).1) ?_
    intro x hx y hy he
    exact (encFacts x hx).2.symm.trans ((congrArg (unc n) he).trans (encFacts y hy).2)
  simp only [dsplit,card_sigma,card_product] at hc
  refine le_trans ?_ (additiveMoment n)
  unfold tau
  exact_mod_cast hc

theorem totalSum (l : List Pair) (f : Pair → ℤ) (hl : l.Nodup) :
    total l f = ∑ t ∈ l.toFinset, f t := by
  rw [List.sum_toFinset f hl]
  clear hl
  induction l with
  | nil => simp [total]
  | cons a l ih => simp [total,ih]

theorem bothSum (n : ℕ) (f : Pair → Pair → ℤ) :
    both (pairs n) f = ∑ t ∈ (pairs n).toFinset ×ˢ (pairs n).toFinset, f t.1 t.2 := by
  simp only [both,totalSum _ _ (uniquePairs n),sum_product]

theorem tailEq (n K : ℕ) (φ : ℕ → ℤ) (w : Bool) :
    exactE K 1 φ w n = both (pairs n) (tailPart K 1 φ (kernel w n)) := by
  unfold both exactE
  apply congrArg (total (pairs n))
  funext p
  conv => rhs; arg 1; rw [← triangle n]
  rw [← masked]
  apply congrArg (total (square n))
  funext q
  unfold tailPart
  rw [expandedCorrect]
  by_cases h : q.2 < q.1 <;> simp [h]

theorem kernelBound (n : ℕ) (w : Bool) (t : Pair × Pair) (ht : t ∈ shapes n) :
    ‖(kernel w n t.1 t.2 : ℂ)‖ ≤ (n : ℝ) := by
  simp only [shapes,mem_filter,mem_product,List.mem_toFinset] at ht
  have hn := positiveM n t.1 t.2 ht.1.1 ht.1.2
  rw [ht.2] at hn
  have hg : gap t.1 t.2 ≤ n :=
    (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)).trans
      ((Nat.le_add_right _ _).trans_eq ht.2)
  cases w
  · simpa [kernel,ht.2] using (show (1:ℝ) ≤ n by exact_mod_cast hn)
  · simpa [kernel,ht.2] using (show (gap t.1 t.2 : ℝ) ≤ n by exact_mod_cast hg)

theorem boundedBoth (n : ℕ) (w : Bool) (f : Pair → Pair → ℤ)
    (hf : ∀ p q, f p q = 0 ∨ f p q = kernel w n p q) :
    ‖(both (pairs n) f : ℂ)‖ ≤ 8*(n : ℝ)^2*log (2*n)^3 := by
  have he : both (pairs n) f = ∑ t ∈ shapes n, f t.1 t.2 := by
    rw [bothSum,shapes,sum_filter]
    apply sum_congr rfl
    intro t _
    by_cases h : m t.1 t.2 = n
    · simp [h]
    rcases hf t.1 t.2 with z|z <;> simp [z,kernel,h]
  rw [he,Int.cast_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _t ∈ shapes n, (n : ℝ) := by
      apply sum_le_sum
      intro t ht
      rcases hf t.1 t.2 with z|z
      · simp [z]
      · rw [z]; exact kernelBound n w t ht
    _ = ((shapes n).card : ℝ) * n := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right (shapeBound n) (Nat.cast_nonneg n)).trans_eq (by ring)
end Rectangles.Counts

namespace Rectangles.Analysis
open Finset Counts

theorem convexBound {K : ℕ} {μ : ℕ → ℝ} (pos : ∀ h, 0 ≤ μ h)
    (mass : ∑ h ∈ range K, μ h = 1) (A : ℕ → ℂ) {B : ℝ} (ha : ∀ h, ‖A h‖ ≤ B) :
    ‖∑ h ∈ range K, (μ h : ℂ) * A h‖ ≤ B := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ h ∈ range K, μ h * B := by
      apply sum_le_sum
      intro h _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pos h)]
      exact mul_le_mul_of_nonneg_left (ha h) (pos h)
    _ = _ := by rw [← sum_mul,mass,one_mul]

theorem rationalGrowth {K : ℕ} {μ : ℕ → ℝ} (pos : ∀ h, 0 ≤ μ h)
    (mass : ∑ h ∈ range K, μ h = 1) (w : Bool) :
    growth 8 (rationalCoeff K μ w) := by
  intro n
  apply convexBound pos mass (fun h => (exactS (cutoff K h) w n : ℂ))
  intro h
  apply boundedBoth n w
  intro p q
  unfold mainPart cutoff
  split <;> simp

theorem correctionGrowth {K : ℕ} {μ : ℕ → ℝ} (pos : ∀ h, 0 ≤ μ h)
    (mass : ∑ h ∈ range K, μ h = 1) (w : Bool) :
    growth 8 (correctionCoeff K μ w) := by
  intro n
  apply convexBound pos mass (fun h => (exactE K 1 (cutoff K h) w n : ℂ))
  intro h
  rw [tailEq]
  apply boundedBoth n w
  intro p q
  by_cases hp : p.1 ≤ K <;> by_cases hq : q.1 ≤ K+h <;> simp [tailPart,cutoff,hp,hq]

#print axioms rationalGrowth
#print axioms correctionGrowth
end Rectangles.Analysis
