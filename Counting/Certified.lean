import Leakage
import Bridge

noncomputable section
namespace Rectangles.Analysis
open Finset

def precision (N : ℕ) := Nat.clog 2 (N+2)
def root (M : ℕ) := Complex.exp (2 * Real.pi * Complex.I / M)
def cutoff (K h i : ℕ) : ℤ := if i ≤ K+h then 1 else 0
def rationalCoeff (K : ℕ) (μ : ℕ → ℝ) (w : Bool) (i : ℕ) : ℂ :=
  ∑ h ∈ range K, (μ h : ℂ) * (exactS (cutoff K h) w i : ℂ)
def correctionCoeff (K : ℕ) (μ : ℕ → ℝ) (w : Bool) (i : ℕ) : ℂ :=
  ∑ h ∈ range K, (μ h : ℂ) * (exactE K 1 (cutoff K h) w i : ℂ)

theorem weightedSplit {N K i : ℕ} (bound : N < (K+1)*(K+1)) (hi : i ≤ N)
    (μ : ℕ → ℝ) (mass : ∑ h ∈ range K, μ h = 1) (w : Bool) :
    rationalCoeff K μ w i + correctionCoeff K μ w i = (raw w i : ℂ) := by
  unfold rationalCoeff correctionCoeff
  rw [← sum_add_distrib]
  have hmass : ∑ h ∈ range K, (μ h : ℂ) = 1 := by exact_mod_cast mass
  calc
    _ = ∑ h ∈ range K, (μ h : ℂ) * (raw w i : ℂ) := by
      apply sum_congr rfl
      intro h _
      have e : exactS (cutoff K h) w i + exactE K 1 (cutoff K h) w i = raw w i := by
        have h1 := combinedCorrect N K i bound hi 1 (cutoff K h)
          (fun j hj => ite_eq_left (by omega : j ≤ K+h)) w
        rw [Int.one_mul] at h1
        exact h1
      rw [← mul_add,← Int.cast_add,e]
    _ = _ := by rw [← sum_mul,hmass,one_mul]

theorem intBudget (D A B : ℤ) (hd : 0 < D)
    (h : ‖(A : ℂ)/D - (B : ℂ)‖ < 1/2) :
    -D < 2*(A-D*B) ∧ 2*(A-D*B) < D := by
  have hc : (D : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hr : 0 < (D : ℝ) := by exact_mod_cast hd
  have key : (A : ℂ)/D - (B : ℂ) = ((A-D*B : ℤ) : ℂ) / D := by
    push_cast
    field_simp
  rw [key,norm_div,Complex.norm_intCast,Complex.norm_intCast,
    abs_of_pos hr,div_lt_iff₀ hr,abs_lt] at h
  have hl : -(D : ℝ) < 2*((A-D*B : ℤ) : ℝ) := by linarith
  have hu : 2*((A-D*B : ℤ) : ℝ) < (D : ℝ) := by linarith
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

theorem errorBudget {S A B T V : ℂ} {b : ℝ}
    (h : ‖V - T‖ ≤ b)
    (sum : ‖A - S‖ + ‖B - V‖ + b < 1/2) :
    ‖A + B - (S + T)‖ < 1/2 := by
  rw [show A + B - (S + T) = ((A-S)+(B-V))+(V-T) by ring]
  exact lt_of_le_of_lt (norm_add_le_of_le (norm_add_le _ _) h) sum

/-- Equation (10) with the pole and sample evaluation errors kept explicit.
    The dyadic output scale D is independent of the real cutoff weights. -/
theorem certifiedOutput {N M K n : ℕ} (hN : 2 ≤ N) (hn : n ≤ N)
    (hM : N < M) (hu : M ≤ 4*N) (bound : N < (K+1)*(K+1))
    (μ : ℕ → ℝ) (mass : ∑ h ∈ range K, μ h = 1)
    (C : ℝ) (hc : 0 ≤ C) (ha : ∀ w, growth C (correctionCoeff K μ w))
    (D : ℤ) (hd : 0 < D) (s e : Estimates) (U : Bool → ℕ → ℂ)
    (check : ∀ w i, 0 < i → i ≤ N →
      let r := radius M (precision N)
      let ζ := root M
      ‖(s w i : ℂ)/D - rationalCoeff K μ w i‖ +
      ‖(e w i : ℂ)/D - recoverAt M i r ζ (U w)‖ +
      ((r^N)⁻¹ * meanNorm M (fun j => U w j - sample (correctionCoeff K μ w) r ζ j)
        + budget C N) < 1/2) :
    output N D s e n = formula N n := by
  refine outputCorrect N K bound D hd (fun _ => D) (fun _ _ => rfl) s e ?_ n hn
  intro w i hi hiN
  dsimp only
  rw [combinedCorrect N K i bound hiN D _ (fun _ _ => rfl) w]
  apply intBudget D (s w i + e w i) (raw w i) hd
  rw [Int.cast_add,add_div,← weightedSplit bound hiN μ mass w]
  have hm : 0 < M := by omega
  have hp : N ≤ 2 ^ precision N :=
    (Nat.le_add_right N 2).trans (Nat.le_pow_clog (by decide : 1 < 2) (N+2))
  obtain ⟨hr,hr1⟩ := radiusUnit M (precision N) hm
  have hz : IsPrimitiveRoot (root M) M := Complex.isPrimitiveRoot_exp M hm.ne'
  have he := sampleError hz hM hiN hr hr1.le (absolute hc (ha w) hr hr1) (U w)
  have ht := leakageBound hc (ha w) hN hiN hM hu hp
  exact errorBudget (he.trans (add_le_add le_rfl ht)) (check w i hi hiN)

#print axioms weightedSplit
#print axioms certifiedOutput
end Rectangles.Analysis
