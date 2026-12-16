import FastPanelCount

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

noncomputable def atIndex (N s j t : ℕ) := center N t (row N t j) (col N t s j)

theorem site (hn : 2^32 ≤ N) (hj : j ∈ indices N.sqrt) (ha : active N s j) (t : ℕ) :
    row N t j < side N t ∧ col N t s j < cols N t ∧
    ‖atIndex N s j t‖ ≤ 1 ∧ ‖safePoint N s^j‖ ≤ 1 ∧
    N.sqrt * ‖safePoint N s^j - atIndex N s j t‖ ≤ stepSize t := by
  obtain ⟨hl,hr⟩ := indicesOK hn hj ha t
  rw [← exactPoint N s j]
  exact ⟨hl,hr,disk _ _ _,disk _ _ _,within hn t j _⟩

theorem gridCertificate (k : ℕ) :
    ∃ C : ℕ, ∀ N, 2^32 ≤ N →
      sites N (coarse N) * (precision N)^k * N.sqrt ≤ C*(N+1) ∧
      sites N (fine N) * (precision N)^k ≤ C*(N+1) ∧
      ∀ s j, j ∈ indices N.sqrt → active N s j →
        ∀ t, row N t j < side N t ∧ col N t s j < cols N t ∧
          ‖atIndex N s j t‖ ≤ 1 ∧
          N.sqrt * ‖safePoint N s^j - atIndex N s j t‖ ≤ stepSize t := by
  refine ⟨siteFactor k,fun N hn ↦ ⟨coarseBound N k,fineBound N k,?_⟩⟩
  intro s j hj ha t
  obtain ⟨hl,hr,hc,_,he⟩ := site hn hj ha t
  exact ⟨hl,hr,hc,he⟩

end Rectangles.Analysis.Digits.Fast.Panel
