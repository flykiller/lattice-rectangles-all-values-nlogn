import FastPanelTransfer

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

def ancestor (N i : ℕ) := row N (coarse N) (i*pitch N (fine N))

def arcAncestor (N j : ℕ) := j*arcPitch N (fine N)/arcPitch N (coarse N)

noncomputable def target (N i j : ℕ) := center N (fine N) i j

noncomputable def origin (N i j : ℕ) :=
  center N (coarse N) (ancestor N i) (arcAncestor N j)

noncomputable def shifted (N g i j : ℕ) (b : Bool) :=
  translate (terms g) (coeff N b (origin N i j)) (target N i j - origin N i j)

theorem ancestorBound (hi : i < side N (fine N)) :
    ancestor N i < side N (coarse N) := by
  apply inside
  exact (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hi)).trans (Nat.div_mul_le_self _ _)

theorem arcAncestorBound (hj : j < cols N (fine N)) :
    arcAncestor N j < cols N (coarse N) := by
  apply insideCol
  exact (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hj)).trans (Nat.div_mul_le_self _ _)

theorem originNear (hn : 2^32 ≤ N) (i j : ℕ) :
    N.sqrt * ‖target N i j-origin N i j‖ ≤ stepSize (coarse N) :=
  within hn (coarse N) (i*pitch N (fine N)) (j*arcPitch N (fine N))

theorem centers (hn : 2^32 ≤ N) (hj : j ∈ indices N.sqrt)
    (ha : active N s j) :
    let a := row N (fine N) j
    let r := col N (fine N) s j
    a < side N (fine N) ∧ r < cols N (fine N) ∧
    ancestor N a < side N (coarse N) ∧ arcAncestor N r < cols N (coarse N) ∧
    N.sqrt * ‖target N a r-origin N a r‖ ≤ stepSize (coarse N) ∧
    N.sqrt * ‖safePoint N s^j-target N a r‖ ≤ stepSize (coarse N)^2 := by
  obtain ⟨hl,hr,_,_,he⟩ := site hn hj ha (fine N)
  rw [distance] at he
  exact ⟨hl,hr,ancestorBound hl,arcAncestorBound hr,originNear hn _ _,he⟩

theorem transferError (hn : 2^32 ≤ N) (g i j : ℕ) (b : Bool) (hx : ‖x‖ ≤ 1)
    (hz : N.sqrt * ‖x-target N i j‖ ≤ stepSize (fine N)) :
    ‖value N b x - evaluate (shorter g) (shifted N g i j b) (x-target N i j)‖ ≤
      stepSize (g*precision N)/4 * 3 := by
  rw [distance] at hz
  have h := transferred (by omega : 0 < N) b (disk _ _ _) (disk _ _ _) hx (originNear hn i j)
    hz (half N) (lengths g).1 (lengths g).2
  exact h.trans (mul_le_mul_of_nonneg_right
    (by rw [powerStep]; exact scaled (factorBit N b) (sufficient hn g)) (by norm_num))

end Rectangles.Analysis.Digits.Fast.Panel
