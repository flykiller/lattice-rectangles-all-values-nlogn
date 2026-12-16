import FastPanelLadder

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

def radialCode (N : ℕ) := Digits.inv 1 (radialInv N)

def digits (N j r : ℕ) :=
  Digits.mul (Digits.mul (Ladder.raise (radialCode N) j) (phase (grid N) r))
    (phase (grid N) (back N))

def node (N t i j : ℕ) := digits N (i*pitch N t) (j*arcPitch N t)

theorem radialGood' (hn : 2 ≤ N) : Good (radialCode N) (boosted N:ℂ) := by
  have hp : 0 < boosted N := (radiusUnit _ _ (gridAll N).1).1
  have he : ‖((boosted N:ℂ)⁻¹)⁻¹‖ ≤ (↑(1:ℕ):ℝ) := by
    rw [inv_inv,Nat.cast_one]
    exact radial N
  have h := (radialGood hn).inverse (inv_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne')) he
  rw [inv_inv] at h
  exact h

theorem digitsGood (hn : 2 ≤ N) (j r : ℕ) : Good (digits N j r) (point N j r) :=
  ((Ladder.correct (radialGood' hn) (radial N) j).product
    (goodPhase (gridAll N).1 r)).product (goodPhase (gridAll N).1 _)

theorem nodeGood (hn : 2 ≤ N) (t i j : ℕ) :
    Good (node N t i j) (center N t i j) := digitsGood hn _ _

theorem nodeBound (N t i j : ℕ) : (node N t i j).bound = 1 := rfl

end Rectangles.Analysis.Digits.Fast.Panel
