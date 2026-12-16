import FastCatalogArithmetic
import FastFieldCore
import FastInterpError
namespace Rectangles.Analysis.Digits.Fast.Interp
open Line Line.Fixed Safe Far Finset
open Series (asC Fraction)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s n k d b : ℕ}

open Nodal (orders)
open Level
variable {a c : ℕ} {w p : Bool}


namespace Ball

structure Valid (a : ℕ) (u : Ball) (z : ℂ) : Prop where
  size : ‖z‖ ≤ (u.cap:ℝ)
  error : ‖Series.val u.out - z‖ ≤ (u.cap:ℝ)*stepSize a


variable {u v : Ball} {z y : ℂ}
theorem Valid.plus (h : Valid a u z) (g : Valid a v y) : Valid a (u.plus v) (z+y) := by
  constructor
  · rw [Ball.plus,Nat.cast_add]
    exact (norm_add_le _ _).trans (add_le_add h.size g.size)
  · rw [plusEq, Ball.plus,Nat.cast_add,add_mul]
    exact Level.sumPair h.error g.error

theorem Valid.neg (h : Valid a u z) : Valid a u.neg (-z) := by
  constructor
  · rw [norm_neg]; exact h.size
  · rw [Ball.neg,Series.oppositeEq,neg_sub_neg,norm_sub_rev]; exact h.error

theorem Valid.product (h : Valid a u z) (g : Valid a v y) :
    Valid a (u.product v) (z*y) := by
  have htri : ‖Series.val v.out‖ ≤ ‖Series.val v.out-y‖ + ‖y‖ := by
    simpa only [sub_zero] using norm_sub_le_norm_sub_add_norm_sub (Series.val v.out) y 0
  have he : ‖Series.val v.out‖ ≤ 2*(v.cap:ℝ) :=
    htri.trans ((add_le_add
      (g.error.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (stepSmall _))) g.size).trans_eq
        (by ring))
  constructor
  · simp only [Ball.product,Nat.cast_mul,Nat.cast_ofNat,norm_mul]
    exact (mul_le_mul h.size g.size (norm_nonneg _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num))
        (Nat.cast_nonneg _))
  · rw [productEq,show Series.val u.out * Series.val v.out - z*y =
        (Series.val u.out-z) * Series.val v.out + z*(Series.val v.out-y) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul h.error he (norm_nonneg _) (by unfold stepSize; positivity))
      (mul_le_mul h.size g.error (norm_nonneg _) (Nat.cast_nonneg _))).trans_eq ?_
    simp only [Ball.product,Nat.cast_mul,Nat.cast_ofNat]
    ring

end Ball
end Rectangles.Analysis.Digits.Fast.Interp
