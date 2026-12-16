import FastSeriesQuery
import FastSeedBank
import LineRow

namespace Rectangles.Analysis.Digits.Fast
open Line Line.Fixed
namespace Transfer
def scaled (x : VecZ) (a : ℤ) : VecZ := (x.1*a,x.2*a)

end Transfer
namespace Center
def component (v : VecZ) (d : ℕ) := if d = 1 then v else times v v

end Center
namespace Interp
open Nodal (orders)
open Series (Fraction)
open Level
def off (N : ℕ) (u D : ℤ) :=
  let x := u*128*Short.radius N
  x - nearest x D * D

def normalized (N : ℕ) (f : Fraction) : Fraction :=
  let D := f.den*2^(Series.levelIndex f)
  ⟨off N f.re D,off N f.im D,D⟩

def powZ (x : VecZ) : ℕ → VecZ
  | 0 => (1,0)
  | j+1 => times (powZ x j) x


def raw (n : ℕ) (f : Fraction) (W : MatrixZ n) (v : Fin n → VecZ) :=
  (List.ofFn fun j : Fin n =>
    Transfer.scaled (times (dot n v (W j)) (powZ (f.re,f.im) j.val))
      (f.den^(n-j.val))).sum

def evaluate (n a b : ℕ) (f : Fraction) (W : MatrixZ n) (v : Fin n → VecZ) :=
  Transfer.ratio (b+a) (f.den.toNat^n*n) (raw n f W v)

def applyZ (n N a b : ℕ) (u : Vector VecZ n) (f : Fraction) (v : Fin n → VecZ) :=
  evaluate n a b (normalized N (canonical f)) (table n u) v

def charge (n : ℕ) (v : Fin n → VecZ) := n*mass n v

def column (n : ℕ) (h : Fin n → Fin orders) (N a b : ℕ) (u : Vector VecZ n)
    (f : Fraction) (v : Words.Vector) : Ball :=
  let t := fun i : Fin n => v (h i)
  ⟨applyZ n N a b u f t,charge n t⟩

def inverseStep (N s d a : ℕ) (u : Center.Scales) (r : Row) (left : Bool) :=
  let m := denominator N
  let v := Series.rawPhase N s m r.step r.delta
  let z := if left then (-v.1,-v.2) else v
  (scaleBall N m a d u).product (recipZ (Center.component z d))

structure Bank (n : ℕ) where
  rot : Vector VecZ n
  scalars : Center.Scales

def prepare (n N a : ℕ) : Bank n :=
  ⟨roots n a,Center.prepare N (denominator N) a⟩

def half (n : ℕ) (h : Fin n → Fin orders) (N a b : ℕ) (u : Bank n) (f : Fraction)
    (x y : Ball) (v : Series.Tail) : Ball :=
  let calcZ := column n h N a b u.rot f
  (x.product (calcZ v.plain)).plus (y.product (calcZ v.weighted))

def packet (n : ℕ) (h : Fin n → Fin orders) (N s d a b c : ℕ) (p : Bool) (u : Bank n)
    (r : Row) (v : Series.Packet) : Ball :=
  let x := weight N p (Line.index r v.key.atTerm)
  let y := slopeZ N p r
  let f := v.key.offset
  let L := half n h N a b u (Series.opposite f) x y.neg v.left
  let R := half n h N a b u f x y v.right
  let g := inverseStep N s d a u.scalars r
  (((g true).product L).plus (exactZ c v.term)).plus ((g false).product R)

end Interp
end Rectangles.Analysis.Digits.Fast
