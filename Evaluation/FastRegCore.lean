import LatticeVec
import Mathlib.Data.Nat.Choose.Basic

/- Integer operations shared by the evaluator and its cost and width proofs.
   Keep the analytic interpretations in the modules that prove them. -/
namespace Rectangles.Analysis.Digits.Fast
open Line Line.Fixed

namespace Series
structure Fraction where
  re : ℤ
  im : ℤ
  den : ℤ

end Series

open Series (Fraction)
namespace Interp
def canonical (f : Fraction) : Fraction :=
  if f.den = 0 then ⟨0,0,1⟩ else if f.den < 0 then ⟨-f.re,-f.im,-f.den⟩ else f

-- cap controls both the exact magnitude and the error in units of stepSize a.
structure Ball where
  out : Fraction
  cap : ℕ

namespace Ball
def vec (x : Fraction) : VecZ := (x.re,x.im)

def plus (u v : Ball) : Ball :=
  let x := canonical u.out
  let y := canonical v.out
  ⟨⟨x.re*y.den+y.re*x.den,x.im*y.den+y.im*x.den,x.den*y.den⟩,u.cap+v.cap⟩

def product (u v : Ball) : Ball :=
  let x := times (vec u.out) (vec v.out)
  ⟨⟨x.1,x.2,u.out.den*v.out.den⟩,3*u.cap*v.cap⟩

end Ball

def rational (h t : ℕ) : Ball := ⟨⟨h,0,t⟩,h⟩

end Interp

namespace Parts
def plus (x y : Fraction) := (Interp.Ball.plus ⟨x,0⟩ ⟨y,0⟩).out
def timesQ (x y : Fraction) := (Interp.Ball.product ⟨x,0⟩ ⟨y,0⟩).out

end Parts

namespace Regular
open Interp (Ball)
def natZ (m : ℕ) := Interp.rational m 1

def sumZ (f : ℕ → Ball) : ℕ → Ball
  | 0 => natZ 0
  | j+1 => (sumZ f j).plus (f j)

def powerZ (x : Ball) : ℕ → Ball
  | 0 => natZ 1
  | j+1 => (powerZ x j).product x

def innerZ (v : Array ℕ) (x y u t : Ball) (k : ℕ) :=
  sumZ (fun i =>
    let z := ((powerZ y i).product (powerZ x (k-i))).product (natZ (k.choose i))
    let l := u.product (natZ (v.getD i 0))
    let r := t.product (natZ (v.getD (i+1) 0))
    z.product (l.plus r)) (k+1)

def series (n : ℕ) (data : Array Ball) (v : Array ℕ) (x y u t : Ball) :=
  sumZ (fun j => (data.getD j (natZ 0)).product (innerZ v x y u t j)) n

end Regular
end Rectangles.Analysis.Digits.Fast
