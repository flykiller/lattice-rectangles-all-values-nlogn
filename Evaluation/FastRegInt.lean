import FastAdaptiveSum
import FastRegExpand
namespace Rectangles.Analysis.Digits.Fast.Regular
open Line Line.Fixed Safe Far Level Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k : ℕ} {w p : Bool}


theorem natValid (a m : ℕ) : Ball.Valid a (natZ m) (m:ℂ) := by
  simpa only [Nat.cast_one,div_one] using! Interp.rationalValid a m 1

theorem sumValid {f : ℕ → Ball} {g : ℕ → ℂ}
    (h : ∀ i < n, Ball.Valid a (f i) (g i)) :
    Ball.Valid a (sumZ f n) (∑ i ∈ range n, g i) := by
  induction n with
  | zero => simpa [sumZ] using natValid a 0
  | succ n ih =>
    rw [sumZ,sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).plus (h _ (by omega))

theorem powerValid {x : Ball} {z : ℂ} (h : Ball.Valid a x z) (j : ℕ) :
    Ball.Valid a (powerZ x j) (z^j) := by
  induction j with
  | zero => simpa [powerZ] using natValid a 1
  | succ i ih => rw [powerZ,pow_succ]; exact ih.product h

theorem innerValid (v : Array ℕ) (k : ℕ) {x y u t : Ball} {X Y U T : ℂ}
    (hx : Ball.Valid a x X) (hy : Ball.Valid a y Y)
    (hu : Ball.Valid a u U) (ht : Ball.Valid a t T) :
    Ball.Valid a (innerZ v x y u t k) (inner v X Y U T k) := by
  apply sumValid
  intro i _
  exact (((powerValid hy i).product (powerValid hx (k-i))).product (natValid a (k.choose i))).product
    ((hu.product (natValid a _)).plus (ht.product (natValid a _)))

theorem sumCap {f : ℕ → Ball} {g : ℕ → ℕ} (h : ∀ i < n, (f i).cap = g i) :
    (sumZ f n).cap = total g n := by
  induction n with
  | zero => rfl
  | succ j ih =>
    simp only [sumZ,total,Ball.plus,ih (fun i hi => h i (by omega)),h j (by omega)]

theorem powerCap (x : Ball) (k : ℕ) : (powerZ x k).cap = (3*x.cap)^k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    simp only [powerZ,Ball.product,ih,pow_succ]
    ring

def innerLimit (v : Array ℕ) (x y u t k : ℕ) :=
  total (fun i =>
    let z := 3*(3*(3*y)^i*(3*x)^(k-i))*k.choose i
    3*z*(3*u*v.getD i 0 + 3*t*v.getD (i+1) 0)) (k+1)

theorem innerCap (v : Array ℕ) (k : ℕ) (x y u t : Ball) :
    (innerZ v x y u t k).cap = innerLimit v x.cap y.cap u.cap t.cap k := by
  apply sumCap
  intro i _
  simp only [Ball.product,Ball.plus,powerCap,natZ,Interp.rational]

end Rectangles.Analysis.Digits.Fast.Regular
