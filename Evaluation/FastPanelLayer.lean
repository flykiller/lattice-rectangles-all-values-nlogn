import FastPanelMove

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

variable {g B H : ℕ}

def refineGrid (N g H B : ℕ) (A : Chart) :=
  write N (fine N) (shorter g)
    (fun i j b k ↦ (moveCode N g H A i j b k).eval B)

def layer (N g B : ℕ) :=
  let H := coarseScale N g B
  refineGrid N g H B (build N (terms g) H)

def rangeBound (N g : ℕ) := terms g * (2^terms g * mass N g)

theorem layerShape (N g B : ℕ) : sizeOK (layer N g B) (side N (fine N)) (cols N (fine N)) (shorter g) :=
  shape _ _ _ _

theorem layerError (hn : 2^32 ≤ N) (hi : i < side N (fine N)) (hj : j < cols N (fine N))
    (hk : k < shorter g) (b : Bool) (B : ℕ) :
    ‖unpack B (get (layer N g B) i j b k) - shifted N g i j b k‖ ≤ stepSize B := by
  simp only [layer,refineGrid,readBack _ hi hj hk]
  exact (moveAccurate hn hi hj b k B le_rfl).accurate B le_rfl

theorem moveBound (N g H i j r : ℕ) (A : Chart) (b : Bool) :
    (moveCode N g H A i j b r).bound ≤ rangeBound N g := by
  apply le_trans _ (Nat.mul_le_mul_right (2^terms g * mass N g) (Nat.sub_le (terms g) r))
  exact le_of_eq (Tracked.constBound _ (fun k _ ↦ by
    simp only [moveTerm,Digits.mul,binom,limit,parentDigit,Tracked.powerBound,mul_one]))

theorem shiftedBound (hn : 2^32 ≤ N) (hi : i < side N (fine N)) (hj : j < cols N (fine N))
    (b : Bool) (k g : ℕ) : ‖shifted N g i j b k‖ ≤ (rangeBound N g : ℝ) :=
  (moveAccurate (g := g) hn hi hj b k 0 le_rfl).bounded.trans
    (Nat.cast_le.mpr (moveBound _ _ _ _ _ _ _ _))

end Rectangles.Analysis.Digits.Fast.Panel
