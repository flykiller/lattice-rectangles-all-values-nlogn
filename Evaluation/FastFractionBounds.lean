import FastRegCore
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int

namespace Rectangles.Analysis.Digits.Fast
namespace CyclicRow.Width
variable {x y : ℤ} {e f : ℕ}

def Small (e : ℕ) (x : ℤ) := |x| ≤ 2^e
theorem Small.up (hx : Small e x) (h : e ≤ f) : Small f x :=
  le_trans hx (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) h)
theorem Small.prod (hx : Small e x) (hy : Small f y) : Small (e+f) (x*y) := by
  unfold Small at *
  rw [abs_mul,pow_add]
  exact mul_le_mul hx hy (abs_nonneg _) (by positivity)
theorem Small.sum (hx : Small e x) (hy : Small e y) : Small (e+1) (x+y) := by
  unfold Small at *
  rw [pow_succ,mul_two]
  exact (abs_add_le _ _).trans (add_le_add hx hy)
theorem Small.diff (hx : Small e x) (hy : Small e y) : Small (e+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.sum (by simpa only [Small,abs_neg] using hy)

end CyclicRow.Width

namespace TransferWidth
open Series (Fraction)
variable {e f : ℕ} {x y : Fraction}

abbrev Scalar := CyclicRow.Width.Small

structure Fr (e : ℕ) (x : Fraction) : Prop where
  re : Scalar e x.re
  im : Scalar e x.im
  den : Scalar e x.den
  pos : 0 < x.den

theorem Fr.up (hx : Fr e x) (h : e ≤ f) : Fr f x :=
  ⟨hx.re.up h,hx.im.up h,hx.den.up h,hx.pos⟩

theorem Fr.add (hx : Fr e x) (hy : Fr f y) : Fr (e+f+1) (Parts.plus x y) := by
  have ha : Interp.canonical x = x := by rw [Interp.canonical,ite_eq_right hx.pos.ne',ite_eq_right (not_lt.mpr hx.pos.le)]
  have hb : Interp.canonical y = y := by rw [Interp.canonical,ite_eq_right hy.pos.ne',ite_eq_right (not_lt.mpr hy.pos.le)]
  simp only [Parts.plus,Interp.Ball.plus,ha,hb]
  exact ⟨(hx.re.prod hy.den).sum ((hy.re.prod hx.den).up (by omega)),
    (hx.im.prod hy.den).sum ((hy.im.prod hx.den).up (by omega)),
    (hx.den.prod hy.den).up (by omega),mul_pos hx.pos hy.pos⟩

theorem Fr.mul (hx : Fr e x) (hy : Fr f y) : Fr (e+f+1) (Parts.timesQ x y) :=
  ⟨(hx.re.prod hy.re).diff (hx.im.prod hy.im), (hx.re.prod hy.im).sum (hx.im.prod hy.re),
    (hx.den.prod hy.den).up (by omega),mul_pos hx.pos hy.pos⟩

end TransferWidth
end Rectangles.Analysis.Digits.Fast
