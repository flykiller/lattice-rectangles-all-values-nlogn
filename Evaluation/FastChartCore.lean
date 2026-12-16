import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import LatticeCross
import FastFieldCore

/- Integer construction shared by the strip solver and the word-size proof. -/
namespace Rectangles.Analysis
open Line Line.Fixed

namespace Line
def transposeZ (C : ChartZ) : ChartZ :=
  ⟨⟨C.s.B,C.s.A,C.s.b,C.s.a,C.s.l,C.s.r,C.s.ordered⟩,C.o,C.k,C.j⟩

end Line

namespace Digits.Fast.Strip
def ordinate (a D : ℤ) (m : ℕ) (u : VecZ) :=
  4*(m:ℤ)^2*(a*u.1-D*u.2)

def normZ (a D : ℤ) (m : ℕ) (u : VecZ) :=
  max (|u.1| *D) |ordinate a D m u|

def quotient (a b : ℤ) :=
  if b < 0 then nearest (-a) (-b) else if b = 0 then 0 else nearest a b

def pivotInt (a D : ℤ) (m : ℕ) (u v : VecZ) :=
  if |ordinate a D m u| ≤ |u.1| *D then quotient v.1 u.1
  else quotient (ordinate a D m v) (ordinate a D m u)

def reduceInt (a D : ℤ) (m : ℕ) : ℕ → VecZ → VecZ → VecZ × VecZ
  | 0,u,v => (u,v)
  | n+1,u,v =>
    let k := pivotInt a D m u v
    let w : VecZ := (v.1-k*u.1,v.2-k*u.2)
    if 3*normZ a D m u ≤ 4*normZ a D m w then (u,w)
    else reduceInt a D m n w (-u.1,-u.2)

def cellCount (N m : ℕ) : ℤ := 16*(N.sqrt:ℤ)*m

def scale (N m : ℕ) := 2*cellCount N m

def slopeNum (N s m : ℕ) := 2*((s*cellCount N m)/Short.modulus N)+1

def basis (N s m : ℕ) :=
  reduceInt (slopeNum N s m) (scale N m) m (3*(Nat.clog 2 (N+2)+5)) (0,-1) (1,0)

def interval (a D : ℤ) (m R : ℕ) (L : ℤ) (u : VecZ) : ℤ × ℤ :=
  let center := L*(D*u.2-a*u.1)*m
  let gap := (R:ℤ)*normZ a D m u
  let d := D*m
  (-((gap-center)/d),(center+gap)/d)

def extent (I : ℤ × ℤ) :=
  let w := (I.2-I.1).toNat
  if w = 0 then 0 else 2^Nat.clog 2 w

def chart (N s m l r : ℕ) : ChartZ :=
  let b := basis N s m
  let f := interval (slopeNum N s m) (scale N m) m (Short.radius N)
  let i := f l b.2
  let j := f (-(l:ℤ)) b.1
  let o : VecZ := (i.1*b.1.1 + j.1*b.2.1,i.1*b.1.2 + j.1*b.2.2)
  ⟨⟨extent i,extent j,b.1.1,b.2.1,(l:ℤ)-o.1,(max l r:ℕ)-o.1,
     sub_le_sub_right (by exact_mod_cast le_max_left l r) _⟩,o,b.1.2,b.2.2⟩

def flat (c : ChartZ) := decide (c.s.A = 0 ∨ c.s.B = 0)

end Digits.Fast.Strip

namespace Digits.Fast.Box
def sq (p : VecZ) := p.1^2+p.2^2

def orient (N : ℕ) (x : ℤ) (m : ℕ) (C : ChartZ) :=
  if sq (axisA N x m C) < sq (axisA N x m (transposeZ C)) then transposeZ C else C

end Digits.Fast.Box
end Rectangles.Analysis
