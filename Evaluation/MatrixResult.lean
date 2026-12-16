import MatrixBound

namespace Rectangles.Analysis.Digits.Fast.Catalogue.Mass
open Line Finset Polynomial
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

attribute [local irreducible] lower num div matrixBits massQ columns

theorem lowerSum :
    (lower:ℚ) = 2 * ∑ j : J, ((num (radius j)/div (radius j):ℕ):ℚ) := by
  unfold lower
  rw [← unroll,List.map_ofFn,Fin.sum_ofFn,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum]
  rfl

theorem massBounds : (lower:ℚ) ≤ massQ columns ∧ massQ columns ≤ (lower:ℚ)+94 := by
  rw [totalMass, lowerSum]
  exact twoSums (fun j => num (radius j)) (fun j => div (radius j)) divPositive

theorem exactBits : matrixBits = 119 :=
  bitsEq.symm.trans (bitsOfBounds massBounds certificate)
end Rectangles.Analysis.Digits.Fast.Catalogue.Mass
