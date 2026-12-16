import Rational
import Correction

noncomputable section
namespace Rectangles.Analysis
open Finset

theorem pieceNonneg (K T : ℕ) (w : Bool) (k : ℕ) : 0 ≤ piece K T w k := by
  rw [pieceFiber]
  exact sum_nonneg fun _ _ => fiberPos _ _ _ _ _

theorem realAverage (K : ℕ) (μ : ℕ → ℝ) (hp : ∀ h, 0 ≤ μ h)
    (f : ℕ → ℤ) (hf : ∀ h, 0 ≤ f h) :
    ∃ r : ℝ, 0 ≤ r ∧ (∑ h ∈ range K, (μ h : ℂ) * f h) = (r : ℂ) := by
  refine ⟨∑ h ∈ range K, μ h * f h,?_,?_⟩
  · exact sum_nonneg fun h _ => mul_nonneg (hp h) (Int.cast_nonneg (hf h))
  · push_cast
    rfl

theorem nonnegativeCoefficients (K : ℕ) (μ : ℕ → ℝ) (hp : ∀ h, 0 ≤ μ h)
    (w : Bool) (k : ℕ) :
    (∃ r : ℝ, 0 ≤ r ∧ rationalCoeff K μ w k = (r : ℂ)) ∧
    (∃ r : ℝ, 0 ≤ r ∧ correctionCoeff K μ w k = (r : ℂ)) := by
  constructor
  · apply realAverage K μ hp (fun h => exactS (cutoff K h) w k)
    intro h
    rw [firstPiece]
    exact pieceNonneg _ _ _ _
  · apply realAverage K μ hp (fun h => exactE K 1 (cutoff K h) w k)
    intro h
    rw [show cutoff K h = cutoff 0 (K+h) by funext i; simp [cutoff]]
    exact pieceNonneg K (K+h) w k

/-- Lemma 3.1 with the explicit constant 8, for all degrees. The equality
    with the integer target holds through N for each choice of kernel. -/
theorem decomposition {N K : ℕ} (bound : N < (K+1)*(K+1))
    (μ : ℕ → ℝ) (hp : ∀ h, 0 ≤ μ h) (mass : ∑ h ∈ range K, μ h = 1) (w : Bool) :
    growth 8 (rationalCoeff K μ w) ∧ growth 8 (correctionCoeff K μ w) ∧
    (∀ k, (∃ r : ℝ, 0 ≤ r ∧ rationalCoeff K μ w k = (r : ℂ)) ∧
      (∃ r : ℝ, 0 ≤ r ∧ correctionCoeff K μ w k = (r : ℂ))) ∧
    (∀ k ≤ N, rationalCoeff K μ w k + correctionCoeff K μ w k = (raw w k : ℂ)) :=
  ⟨rationalGrowth hp mass w,correctionGrowth hp mass w,nonnegativeCoefficients K μ hp w,
    fun _ hk => weightedSplit bound hk μ mass w⟩

#print axioms decomposition
end Rectangles.Analysis
