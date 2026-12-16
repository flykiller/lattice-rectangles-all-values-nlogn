import FastPoleCore
import FastInterpWeights
namespace Rectangles.Analysis.Digits.Fast.Interp
open Line Line.Fixed Safe Far Finset
open Series (asC Fraction)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s n k d b : ℕ}

open Nodal (orders)
open Level
variable {a c : ℕ} {w p : Bool}


theorem interpError (N a : ℕ) (f : Fraction) (v : Words.Vector) :
    ‖Series.val (applyZ orders N a (Words.rowBits N) (roots orders a) f v) -
      Series.evalAt N (Series.val f) v‖ ≤ (charge orders v:ℝ)*stepSize a := by
  let g := canonical f
  have hp : 0 < g.den := (canonicalSpec f).1
  have hd : 0 < (normalized N g).den := by
    change 0 < g.den*2^Series.levelIndex g
    positivity
  let z := Series.val g
  let t := Series.val (normalized N g)
  let b := Words.rowBits N
  let x := fun i => unpack b (v i)
  have he : Series.evalAt N (Series.val f) v =
      ∑ j : Fin orders, Fixed.component x j.val * t^j.val := by
    rw [← (canonicalSpec f).2, Series.evalAt]
    rw [seriesEq (meshPos N z),← Fin.sum_univ_eq_sum_range]
    simp only [t,pointEq N hp]
    rfl
  rw [applyZ,evaluateEq _ _ hd,he,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hu : ‖t‖ ≤ 1 := unitBound N hp
  calc
    _ ≤ ∑ _j : Fin orders, (mass orders v:ℝ)*stepSize a := by
      refine sum_le_sum ?_
      intro j _
      change ‖coeff a b v j * t^j.val - Fixed.component x j.val * t^j.val‖ ≤ _
      rw [← sub_mul,norm_mul,norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)).trans
        (coeffError a b v j)
    _ = _ := by simp [charge,mul_assoc]

end Rectangles.Analysis.Digits.Fast.Interp
