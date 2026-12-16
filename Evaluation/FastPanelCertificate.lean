import FastPanelCoarse

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

def rough (N g : ℕ) := build N (terms g) (places N g)

noncomputable def test (N g s j : ℕ) (b : Bool) :=
  evaluate (terms g) (decoded (places N g) (rough N g) (row N (coarse N) j)
    (col N (coarse N) s j) b) (safePoint N s^j - atIndex N s j (coarse N))

theorem enoughBits (N g : ℕ) : weightBits N (terms g) (places N g) ≤
    (g+extra (terms g)+terms g+2+12)*precision N := by
  have hp := RegularCount.precisionPos N
  refine (bitWeights _ _ _).trans ?_
  have h := Nat.le_mul_of_pos_right (extra (terms g)) hp
  unfold places
  simp only [Nat.add_mul]
  omega

theorem column (hn : 2^32 ≤ N) (g : ℕ) (hj : j ∈ indices N.sqrt)
    (ha : active N s j) (b : Bool) :
    ‖value N b (safePoint N s ^ j) - test N g s j b‖ ≤ stepSize (g*precision N)/2 := by
  obtain ⟨hl,hr,_,hx,he⟩ := site hn hj ha (coarse N)
  exact used hn g b hl hr hx he le_rfl

/-- Both columns of the same integer table. This statement measures the polynomial
at the exact displacement. The query algorithm rounds the displacement separately. -/
theorem coarseCertificate (g k : ℕ) :
    ∃ C : ℕ, ∀ N, 2^32 ≤ N →
      sizeOK (rough N g) (side N (coarse N)) (cols N (coarse N)) (terms g) ∧
      weightBits N (terms g) (places N g) ≤ C*precision N ∧
      sites N (coarse N) * precision N ^ k * N.sqrt ≤ C*(N+1) ∧
      ∀ s j, j ∈ indices N.sqrt → active N s j →
        ‖Window.W (slope N) (Analysis.order N) (safePoint N s^j) - test N g s j false‖ ≤
          stepSize (g*precision N)/2 ∧
        ‖Window.dotW (slope N) (Analysis.order N) (safePoint N s^j) - test N g s j true‖ ≤
          stepSize (g*precision N)/2 := by
  refine ⟨max (g+extra (terms g)+terms g+2+12) (siteFactor k),?_⟩
  intro N hn
  refine ⟨shape _ _ _ _,(enoughBits N g).trans (Nat.mul_le_mul_right _ (le_max_left _ _)),
    (coarseBound N k).trans (Nat.mul_le_mul_right _ (le_max_right _ _)),?_⟩
  intro s j hj ha
  have hp : 0 < N := by omega
  rw [← undotted hp,← dotted hp]
  exact ⟨column hn g hj ha false,column hn g hj ha true⟩

end Rectangles.Analysis.Digits.Fast.Panel
