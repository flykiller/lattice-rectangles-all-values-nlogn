import FastPanelPieces

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

variable {g B H : ℕ}

def binom (g r k : ℕ) := limit (num ((r+k).choose r)) (2^terms g)

def moveTerm (N g H : ℕ) (A : Chart) (i j : ℕ) (b : Bool) (r k : ℕ) :=
  Digits.mul (binom g r k) (Digits.mul (parentDigit N g H A i j b (r+k))
    (Digits.power (delta N i j) k))

def moveCode (N g H : ℕ) (A : Chart) (i j : ℕ) (b : Bool) (r : ℕ) :=
  Digits.combine (List.range (terms g-r)) (moveTerm N g H A i j b r)

theorem binomGood (hk : k < terms g-r) :
    Good (binom g r k) ((r+k).choose r : ℂ) := by
  refine ⟨?_,(goodNum _).accurate⟩
  rw [Complex.norm_natCast]
  exact Nat.cast_le.mpr ((Nat.choose_le_two_pow _ _).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r+k ≤ terms g)))

theorem moveTracked (hn : 2^32 ≤ N) (hi : i < side N (fine N)) (hj : j < cols N (fine N))
    (hk : k < terms g-r) (b : Bool) (B : ℕ) (hh : coarseScale N g B ≤ H) :
    Tracked (B+extra (terms g)) (moveTerm N g H (build N (terms g) H) i j b r k)
      (((r+k).choose r : ℂ) * coeff N b (origin N i j) (r+k) *
        (target N i j-origin N i j)^k) := by
  let S := shiftScale N g B
  have hc := parentTracked hn hi hj (by omega : r+k < terms g) b
    (show S + extra (mass N g + 1 + 1) + 2 ≤ H from hh)
  have he := (deltaGood hn i j).pow (deltaSmall hn i j) k
  have h := hc.product (Tracked.ofGood he _) (B := S) (by
    simp only [parentDigit,limit,Tracked.powerBound,le_refl])
  rw [mul_assoc]
  exact (Tracked.ofGood (binomGood hk) S).product h (by
    simp only [binom,limit,Digits.mul,parentDigit,Tracked.powerBound,mul_one,S,shiftScale,le_refl])

theorem moveAccurate (hn : 2^32 ≤ N) (hi : i < side N (fine N)) (hj : j < cols N (fine N))
    (b : Bool) (r B : ℕ) (hh : coarseScale N g B ≤ H) :
    Tracked B (moveCode N g H (build N (terms g) H) i j b r) (shifted N g i j b r) := by
  unfold moveCode shifted translate
  apply Tracked.sum (H := B+extra (terms g))
  · exact fun k hk ↦ moveTracked hn hi hj hk b B hh
  · exact Nat.add_le_add_left (extraMonotone (Nat.sub_le _ _)) _

end Rectangles.Analysis.Digits.Fast.Panel
