import FastSinglePoint
namespace Rectangles.Analysis.Digits.Fast
open Line Line.Fixed Safe Level
namespace Interp
open Series (Fraction)
inductive Answer where
  | empty
  | one (i : ℕ)
  | row (r : Row) (powers : Array ℕ) (q : Fraction × Fraction)

abbrev Output := Option (Bundle × Answer × Answer × Answer × Answer)

end Interp

namespace Single
open Interp (Answer exactZ weight)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def needed (N b : ℕ) :=
  let q := 2*N
  b + extra (1*q+q+1) + extra (1+q+1) + extra (2*q*q) + 3 + 2

def frozen (H : ℕ) (v : VecZ) : Code :=
  ⟨1,fun j => Line.ZTransform.shrink (2^(H-j)) v⟩

def kernelAt (N : ℕ) (w : Bool) (x : Code) :=
  if w then momentAt (2*N) x else geomAt (2*N) x

theorem frozenEq (N b : ℕ) (w : Bool) (x : Code) (hx : x.bound = 1) (v : VecZ) :
    let H := needed N b
    (kernelAt N w (frozen H v)).eval b =
      (kernelAt N w (Digits.Cached.stored x H v)).eval b := by
  cases w <;> simp only [kernelAt,Bool.false_eq_true,ite_false,ite_true,momentAt,geomAt,
    mul,inv,sub,add,neg,num,frozen,Digits.Cached.stored,hx]
  all_goals
    simp (disch := simp only [needed]; omega) only [ite_eq_left]

def query (N s b i : ℕ) (w : Bool) (T : Bank) : VecZ :=
  if i = 0 then 0 else
    let H := needed N b
    (kernelAt N w (frozen H (readPoint N s H i T))).eval b

def bits (k c : ℕ) := c + extra (k+1)

def term (N s k c i : ℕ) (w p : Bool) (T : Bank) :=
  let b := bits k c
  ((weight N p i).product (exactZ b (query N s b i w T))).out

def finish (N s k c : ℕ) (w p : Bool) (T : Bank) : Answer → Done
  | .empty => .scalar ⟨0,0,1⟩
  | .one j => .scalar (term N s k c j w p T)
  | .row r v q => .row r v q

end Single
end Rectangles.Analysis.Digits.Fast
