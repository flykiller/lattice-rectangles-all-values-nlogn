import FastRegCore
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Prod

/- Executable definitions used both by the analytic correctness proofs and
   the integer width proofs. No oracle for phases, moments or coefficients. -/
namespace Rectangles.Analysis
open Line Line.Fixed

namespace Line
structure Row where
  start : ℕ
  step : ℕ
  last : ℕ
  base : ℤ
  delta : ℤ

def scan {A : Type} (a : A) (f : ℕ → A → A) : ℕ → Array A
  | 0 => #[a]
  | n+1 =>
    let t := scan a f n
    t.push (f n (t.getD n a))

end Line

namespace Digits
structure Code where
  bound : ℕ
  eval : ℕ → VecZ

end Digits

namespace Digits.Fast.Short
def radius (N : ℕ) : ℕ := 2^((Nat.clog 2 (N+2)+9)/10)

def modulus (N : ℕ) : ℤ := (2:ℤ)^Nat.clog 2 ((3*N+1)/2+1)

end Digits.Fast.Short

namespace Digits.Fast.Level
def denominator (N : ℕ) : ℕ := 2^Nat.clog 2 ((3*N+1)/2+1)

end Digits.Fast.Level

namespace Digits.Fast.Series
def rawPhase (N : ℕ) (x : ℤ) (m b : ℕ) (u : ℤ) : VecZ :=
  (-((b:ℤ)*(2*(Nat.clog 2 (N+2):ℤ)+69)*m), (x*b-u*m)*9*Short.modulus N)

def opposite (f : Fraction) : Fraction := ⟨-f.re,-f.im,f.den⟩

def vector (u : VecZ) : Code :=
  ⟨u.1.natAbs+u.2.natAbs,fun b => (u.1*2^b,u.2*2^b)⟩

structure Counted (α : Type) where
  data : α
  reads : ℕ

def get {α : Type} (a : Counted (Array α)) (i : ℕ) (fallback : α) : Counted α :=
  ⟨a.data.getD i fallback,a.reads+1⟩

end Digits.Fast.Series

namespace Digits.Fast.Level
open Series (Counted)
def two {α : Type} (a : Counted (Array (Array α))) (i j : ℕ) (fallback : α) : Counted α :=
  Series.get (Series.get a i #[]) j fallback

def tabulate {α : Type} (f : ℕ → Counted α) : ℕ → Counted (Array α)
  | 0 => ⟨#[],0⟩
  | i+1 =>
    let t := tabulate f i
    let x := f i
    ⟨t.data.push x.data,t.reads+x.reads⟩

abbrev Powers := Array (Array ℕ)

def powerRow (j n : ℕ) :=
  Line.scan (0:ℕ) (fun i a => a+i^j) n

def makePowers (N d : ℕ) : Powers :=
  Array.ofFn fun j : Fin (d+1) => powerRow j.val (N.sqrt+1)

def powerAt (P : Powers) (n i : ℕ) : Counted ℕ :=
  two ⟨P,0⟩ i (n+1) 0

def takePowers (P : Powers) (n d : ℕ) :=
  tabulate (powerAt P n) (d+1)

end Digits.Fast.Level

namespace Digits.Fast.Transfer
def ratio (b D : ℕ) (v : VecZ) : Series.Fraction :=
  ⟨v.1,v.2,2^b*D⟩

end Digits.Fast.Transfer

namespace Digits.Fast.Interp
abbrev MatrixZ (n : ℕ) := Fin n → Fin n → VecZ

def dot (n : ℕ) (u v : Fin n → VecZ) :=
  (List.ofFn fun i : Fin n => times (u i) (v i)).sum

def table (n : ℕ) (u : Vector VecZ n) : MatrixZ n :=
  fun j i => u[(i.val*j.val)%n]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))

def mass (n : ℕ) (v : Fin n → VecZ) :=
  (List.ofFn fun i => (Series.vector (v i)).bound).sum

def exactZ (b : ℕ) (v : VecZ) : Ball :=
  ⟨Transfer.ratio b 1 v,(Series.vector v).bound⟩

def weight (N : ℕ) (p : Bool) (i : ℕ) :=
  if p then rational i N.sqrt else rational 1 1

def slopeZ (N : ℕ) (p : Bool) (r : Row) :=
  if p then rational r.step N.sqrt else rational 0 1

end Digits.Fast.Interp

namespace Digits.Fast.Single
inductive Done where
  | scalar (x : Series.Fraction)
  | row (r : Row) (powers : Array ℕ) (q : Series.Fraction × Series.Fraction)

end Digits.Fast.Single

namespace Digits.Fast.Regular
open Series (Fraction)
open Interp (Ball)
open Level
structure Bank where
  scale : Fraction
  data : Array Ball

def componentZ (n a b : ℕ) (v : Fin n → VecZ) (u : Vector VecZ n) (j : Fin n) : Ball :=
  ⟨Transfer.ratio (b+a) n (Interp.dot n v (Interp.table n u j)),Interp.mass n v⟩

def coefficient (n N a b : ℕ) (v : Fin n → VecZ) (u : Vector VecZ n) (j : Fin n) :=
  (componentZ n a b v u j).product (natZ ((16*Short.radius N)^j.val))

def phaseZ (N s i : ℕ) (u : ℤ) (T : Bank) : Ball :=
  let v : Ball := ⟨T.scale,8⟩
  v.product (Interp.exactZ 0 (Series.rawPhase N s (denominator N) i u))

def evaluate (n N s : ℕ) (p : Bool) (r : Row) (v : Array ℕ) (T : Bank) :=
  let x := phaseZ N s r.start r.base T
  let y := phaseZ N s r.step r.delta T
  let u := Interp.weight N p r.start
  let t := Interp.slopeZ N p r
  series n T.data v x y u t

def pole (w : Bool) (v : Fraction × Fraction) : Fraction :=
  if w then v.1 else Series.opposite v.2

def merge (w : Bool) (q : Fraction × Fraction) (x : Ball) : Fraction :=
  (Interp.Ball.plus ⟨pole w q,0⟩ x).out

def row (n N s : ℕ) (w p : Bool) (T : Bank) : Single.Done → Fraction
  | .scalar x => x
  | .row r v q => merge w q (evaluate n N s p r v T)

end Digits.Fast.Regular
end Rectangles.Analysis
