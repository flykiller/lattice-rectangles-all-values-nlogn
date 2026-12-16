import FastPanelFine

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

/-- The active request uses the fine chart constructed from a single coarse
chart. Both window columns retain at most half the coefficients rounded up. -/
theorem fineCertificate (g k : ℕ) :
    ∃ C : ℕ, ∀ N, 2^32 ≤ N →
      sizeOK (layer N g (places N g)) (side N (fine N)) (cols N (fine N)) (shorter g) ∧
      weightBits N (terms g) (coarseScale N g (places N g)) ≤ C*precision N ∧
      (sites N (coarse N) * N.sqrt + sites N (fine N)) * precision N ^ k ≤ C*(N+1) ∧
      ∀ s j, j ∈ indices N.sqrt → active N s j →
        ‖Window.W (slope N) (Analysis.order N) (safePoint N s^j) -
          sample N g (places N g) s j false‖ ≤ stepSize (g*precision N) ∧
        ‖Window.dotW (slope N) (Analysis.order N) (safePoint N s^j) -
          sample N g (places N g) s j true‖ ≤ stepSize (g*precision N) := by
  let c := g+extra (terms g)+originWidth g+terms g+14
  refine ⟨max c (siteFactor k+siteFactor k),?_⟩
  intro N hn
  refine ⟨layerShape _ _ _,(digitsNeeded N g).trans (Nat.mul_le_mul_right _ (le_max_left _ _)),
    ?_,?_⟩
  · apply le_trans _ (Nat.mul_le_mul_right _ (le_max_right _ _))
    rw [add_mul,add_mul,mul_right_comm (sites N (coarse N))]
    exact add_le_add (coarseBound N k) (fineBound N k)
  · intro s j hj ha
    have hp : 0 < N := by omega
    rw [← undotted hp,← dotted hp]
    exact ⟨sampleError hn hj ha false le_rfl,sampleError hn hj ha true le_rfl⟩

end Rectangles.Analysis.Digits.Fast.Panel
