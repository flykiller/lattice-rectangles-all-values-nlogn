import FastRegCore
import FastRegCount

/- The tree describes evaluation without sharing powers. It is a witness for
   the arithmetic trace, not an array that has to be allocated by the RAM. -/
namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Interp (Ball)
open Regular (natZ powerZ sumZ innerZ series)

inductive Op where
  | plus
  | product

def Op.apply : Op → Ball → Ball → Ball
  | .plus => Ball.plus
  | .product => Ball.product

/-- The five operand pairs used in the two numerators and the denominator.
    The separate propagation of the error cap is not charged here. -/
def Op.pairs (op : Op) (a b : Ball) : List (ℤ × ℤ) :=
  match op with
  | .plus =>
    let x := Interp.canonical a.out
    let y := Interp.canonical b.out
    [(x.re,y.den), (y.re,x.den), (x.im,y.den), (y.im,x.den), (x.den,y.den)]
  | .product =>
    let x := a.out
    let y := b.out
    [(x.re,y.re), (x.im,y.im), (x.re,y.im), (x.im,y.re), (x.den,y.den)]

inductive Expr where
  | input (x : Ball)
  | node (op : Op) (left right : Expr)

namespace Expr

def run : Expr → Ball
  | .input x => x
  | .node op a b => op.apply a.run b.run

def work : Expr → ℕ
  | .input _ => 0
  | .node _ a b => a.work + b.work + 1

def trace : Expr → List (ℤ × ℤ)
  | .input _ => []
  | .node op a b => a.trace ++ b.trace ++ op.pairs a.run b.run

theorem trace_length (e : Expr) : e.trace.length = 5 * e.work := by
  induction e with
  | input => rfl
  | node op a b ha hb =>
    have h : (op.pairs a.run b.run).length = 5 := by cases op <;> rfl
    rw [trace, List.length_append, List.length_append, ha, hb, h, work]
    omega

def power (x : Ball) : ℕ → Expr
  | 0 => .input (natZ 1)
  | k+1 => .node .product (power x k) (.input x)

def sum (f : ℕ → Expr) : ℕ → Expr
  | 0 => .input (natZ 0)
  | k+1 => .node .plus (sum f k) (f k)

def term (v : Array ℕ) (x y u t : Ball) (k i : ℕ) : Expr :=
  let z := node .product (node .product (power y i) (power x (k-i))) (input (natZ (k.choose i)))
  let l := node .product (input u) (input (natZ (v.getD i 0)))
  let r := node .product (input t) (input (natZ (v.getD (i+1) 0)))
  node .product z (node .plus l r)

def inner (v : Array ℕ) (x y u t : Ball) (k : ℕ) := sum (term v x y u t k) (k+1)

def loop (n : ℕ) (data : Array Ball) (v : Array ℕ) (x y u t : Ball) :=
  sum (fun k ↦ node .product (input (data.getD k (natZ 0))) (inner v x y u t k)) n

variable (data : Array Ball) (v : Array ℕ) (x y u t : Ball)

theorem power_run (k : ℕ) : (power x k).run = powerZ x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [power, run, ih]; rfl

theorem sum_run (f : ℕ → Expr) (k : ℕ) :
    (sum f k).run = sumZ (fun i ↦ (f i).run) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sum, run, ih]; rfl

theorem inner_run (k : ℕ) : (inner v x y u t k).run = innerZ v x y u t k := by
  simp only [inner, sum_run, term, run, Op.apply, power_run, innerZ]

theorem loop_run (n : ℕ) : (loop n data v x y u t).run = series n data v x y u t := by
  simp only [loop, sum_run, run, Op.apply, inner_run, series]

theorem power_work (k : ℕ) : (power x k).work = powers k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [power, work, ih]; rfl

theorem inner_work (k m : ℕ) :
    (sum (term v x y u t k) m).work = innerPrefix k m := by
  induction m with
  | zero => rfl
  | succ i ih =>
    simp only [sum, work, ih, term, power_work, innerPrefix, Nat.add_zero]

theorem loop_work (n : ℕ) : (loop n data v x y u t).work = outer n := by
  unfold loop
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sum, work, ih, work, work, inner, inner_work, outer]
    omega

theorem loop_trace (n : ℕ) : (loop n data v x y u t).trace.length = 5 * outer n := by
  rw [trace_length, loop_work]

theorem trace128 : (loop 128 data v x y u t).trace.length = 3785280 :=
  (loop_trace data v x y u t 128).trans cost128

#print axioms loop_run
#print axioms trace128
end Expr
end Rectangles.Analysis.Digits.Fast.RegularCount
