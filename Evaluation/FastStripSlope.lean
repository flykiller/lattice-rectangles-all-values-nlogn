import FastChartCore
import FastStripBasis
namespace Rectangles.Analysis.Digits.Fast.Strip
open Line Line.Fixed Safe Far
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
variable {N s m l r : ℕ} {D : ℤ}


theorem scalePos (hm : 0 < m) (hk : m ≤ 2*N.sqrt) : 0 < scale N m := by
  have hh : 0 < N.sqrt := by omega
  unfold scale cellCount
  positivity

theorem slopeEq (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (s : ℕ) :
    (slopeNum N s m:ℝ)/scale N m = middle N s m := by
  have hg : (Short.modulus N:ℝ) = grid N := by simp [Short.modulus,grid]
  have hq : 0 < Short.modulus N := by unfold Short.modulus; positivity
  have hx : (cellCount N m:ℝ) = (uniformPlan N m).J := by simp [cellCount,uniformPlan]
  have hp : (0:ℝ) < (uniformPlan N m).J := by
    have hh : 0 < N.sqrt := by omega
    simp only [uniformPlan]; positivity
  have hf : ⌊(s:ℝ)/grid N * (uniformPlan N m).J⌋ =
      (s*cellCount N m)/Short.modulus N := by
    rw [← hg,← hx,div_mul_eq_mul_div,← Int.cast_natCast (R:=ℝ) s,← Int.cast_mul]
    exact floorRatio _ _ hq
  unfold slopeNum scale middle Line.angle localX
  dsimp only
  rw [hf]
  push_cast
  rw [hx]
  field_simp
  ring

theorem basisEq (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (s : ℕ) :
    basis N s m = basisZ N m (middle N s m) := by
  rw [basis,reduceEq _ (scalePos hm hk),slopeEq hm hk]
  rfl

theorem basisSpec (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (s : ℕ) :
    let b := basis N s m
    crossZ b.1 b.2 = 1 ∧ sizeZ (factorZ m) (middle N s m) b.1 *
      sizeZ (factorZ m) (middle N s m) b.2 ≤ 3*factorZ m := by
  rw [basisEq hm hk]
  exact basisBound hm hk _

end Rectangles.Analysis.Digits.Fast.Strip
