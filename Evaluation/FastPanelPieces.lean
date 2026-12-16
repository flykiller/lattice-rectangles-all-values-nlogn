import FastPanelTrackedSum

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

variable {g B H : ℕ}

def mass (N g : ℕ) := N.sqrt * magnitude N (terms g)

def shiftScale (N g B : ℕ) := B + extra (terms g) + extra (2^terms g + mass N g + 1)

def coarseScale (N g B : ℕ) := shiftScale N g B + extra (mass N g + 1 + 1) + 2

def parentDigit (N g H : ℕ) (A : Chart) (i j : ℕ) (b : Bool) (k : ℕ) :=
  limit (Single.frozen H (get A (ancestor N i) (arcAncestor N j) b k)) (mass N g)

def delta (N i j : ℕ) :=
  limit (Digits.sub (node N (fine N) i j) (node N (coarse N) (ancestor N i) (arcAncestor N j))) 1

theorem deltaSmall (hn : 2^32 ≤ N) (i j : ℕ) : ‖target N i j-origin N i j‖ ≤ 1 :=
  smallGap (by omega : 0 < N) (originNear hn i j)

theorem deltaGood (hn : 2^32 ≤ N) (i j : ℕ) :
    Good (delta N i j) (target N i j - origin N i j) := by
  have hn' : 2 ≤ N := by omega
  exact ⟨by simpa only [delta,limit,Nat.cast_one] using deltaSmall hn i j,
    ((nodeGood hn' _ _ _).minus (nodeGood hn' _ _ _)).accurate⟩

theorem massBound (hn : 2 ≤ N) (hc : ‖c‖ ≤ 1) (hk : k < terms g) (b : Bool) :
    ‖coeff N b c k‖ ≤ (mass N g : ℝ) := by
  refine (coeffBound hn hc b k).trans ?_
  rw [mass,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (Nat.pow_le_pow_right (by omega) (by omega : k+1+1 ≤ terms g+1))) (by positivity)

theorem parentTracked (hn : 2^32 ≤ N) (hi : i < side N (fine N)) (hj : j < cols N (fine N))
    (hk : k < terms g) (b : Bool) (hb : B+2 ≤ H) :
    Tracked B (parentDigit N g H (build N (terms g) H) i j b k)
      (coeff N b (origin N i j) k) :=
  Tracked.frozen (stored (by omega : 2 ≤ N) (ancestorBound hi) (arcAncestorBound hj) hk b H)
    (massBound (by omega) (disk _ _ _) hk b) hb

theorem extraMonotone (h : i ≤ j) : extra i ≤ extra j := by
  unfold extra
  exact Nat.clog_mono_right _ (by omega)

end Rectangles.Analysis.Digits.Fast.Panel
