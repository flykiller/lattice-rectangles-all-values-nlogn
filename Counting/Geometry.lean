import Tilted
import Dyadic

namespace Rectangles.Geometry
open Finset Analysis

theorem directSum (n k : ℕ) (hk : k ≤ n) (U V : ℕ → ℤ) :
    direct U V n k = ∑ i ∈ Icc 1 k, (boxCost n i * U i + room n i * V i) := by
  induction k with
  | zero => simp [direct]
  | succ k ih =>
    rw [direct,ih (by omega),sum_Icc_succ_top (by omega),boxCost,roomCast hk,sq]

/-- Equation (1) counts unordered sets of vertices. The specification
    on the right is independent of thresholds, directions and weights. -/
theorem formulaCounts {n N : ℕ} (hn : n ≤ N) :
    formula N n = ((rectangles n).card : ℤ) := by
  rw [catalogCount hn,classSum,baselineCount hn,squareSum hn,strictSum,formula,
    directSum n _ (Nat.sub_le _ _),mul_sum,mul_sum,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold X Y
  ring

theorem exactCount (N n : ℕ) (hn : n ≤ N) :
    output N 1 (exactS (fun _ => 1)) (exactE (Nat.sqrt N) 1 (fun _ => 1)) n =
      ((rectangles n).card : ℤ) :=
  (exactOutput N _ (Nat.lt_succ_sqrt N) 1 (by decide)
    (fun _ => 1) (fun _ _ => rfl) n hn).trans (formulaCounts hn)

/-- One common threshold works for every grid in the requested prefix. -/
theorem activeCounts :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n ≤ N, activeOutput N n = ((rectangles n).card : ℤ) := by
  obtain ⟨A,hA⟩ := activeCorrect
  exact ⟨A,fun N hN n hn => (hA N hN n hn).trans (formulaCounts hn)⟩

theorem robustCounts :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ S U Z : ℕ → ℂ,
      (∀ k, 0 < k → k ≤ N → numericalError N S U Z k ≤ 1/4) →
        ∀ n ≤ N, countFrom N Z n = ((rectangles n).card : ℤ) := by
  obtain ⟨A,hA⟩ := robustRecovery
  exact ⟨A,fun N hN S U Z h n hn => (hA N hN S U Z h n hn).trans (formulaCounts hn)⟩

theorem dyadicCounts :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n ≤ N,
      countFrom N (estimateQ N) n = ((rectangles n).card : ℤ) := by
  obtain ⟨A,hA⟩ := dyadicCorrect
  exact ⟨A,fun N hN n hn => (hA N hN n hn).trans (formulaCounts hn)⟩

theorem allCounts :
    ∃ cut : ℕ, ∀ N n : ℕ, n ≤ N → hybrid cut N n = ((rectangles n).card : ℤ) := by
  obtain ⟨cut,h⟩ := allSizes
  exact ⟨cut,fun N n hn => (h N n hn).trans (formulaCounts hn)⟩

#print axioms formulaCounts
#print axioms exactCount
#print axioms activeCounts
#print axioms robustCounts
#print axioms dyadicCounts
#print axioms allCounts
end Rectangles.Geometry
