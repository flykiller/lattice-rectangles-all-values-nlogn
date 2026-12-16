import FastSeriesQuery
import FastJobParts
import FastSeedBank

namespace Rectangles.Analysis.Digits.Fast
open Line Line.Fixed
namespace Center
-- Count integer arithmetic only. Field access, branching and width costs are separate.
structure Kernel where
  reScale : ℤ
  imScale : ℤ
  den : ℤ
  rootN : ℕ
  weights : Scales

def constants (N m : ℕ) (a : Scales) : Kernel :=
  ⟨-((2*(Nat.clog 2 (N+2):ℤ)+69)*m),9*Short.modulus N,m,N.sqrt,a⟩

abbrev Count := StateM ℕ
def prodZ (x y : ℤ) : Count ℤ := fun s => (x*y,s+1)
def plusZ (x y : ℤ) : Count ℤ := fun s => (x+y,s+1)
def minusZ (x y : ℤ) : Count ℤ := fun s => (x-y,s+1)
def quotZ (x y : ℤ) : Count ℤ := fun s => (x/y,s+1)

def position (r : Row) (k : ℕ) : Count (ℕ × ℤ) := do
  let i ← (fun s => (r.step*k,s+1) : Count ℕ)
  let j ← (fun s => (r.start+i,s+1) : Count ℕ)
  let u ← prodZ r.delta k
  let t ← plusZ r.base u
  return (j,t)

def phase (a : Kernel) (x : ℤ) (i : ℕ) (u : ℤ) : Count VecZ := do
  let re ← prodZ i a.reScale
  let s ← prodZ x i
  let t ← prodZ u a.den
  let y ← minusZ s t
  let im ← prodZ y a.imScale
  return (re,im)

def square (u : VecZ) : Count VecZ := do
  let rr ← prodZ u.1 u.1
  let ii ← prodZ u.2 u.2
  let ri ← prodZ u.1 u.2
  let re ← minusZ rr ii
  let im ← plusZ ri ri
  return (re,im)

def quotient (a v : VecZ) : Count Series.Fraction := do
  let rr ← prodZ a.1 v.1
  let ii ← prodZ a.2 v.2
  let ir ← prodZ a.2 v.1
  let ri ← prodZ a.1 v.2
  let re ← plusZ rr ii
  let im ← minusZ ir ri
  let s ← prodZ v.1 v.1
  let t ← prodZ v.2 v.2
  let den ← plusZ s t
  return ⟨re,im,den⟩

def scaledQuotient (a v : VecZ) (h t : ℕ) : Count VecZ := do
  let f ← quotient a v
  let u ← prodZ 4 t
  let y ← prodZ u f.den
  let den ← prodZ 2 y
  let w ← prodZ 2 h
  let s ← prodZ w f.re
  let r ← plusZ s y
  let re ← quotZ r den
  let z ← prodZ w f.im
  let i ← plusZ z y
  let im ← quotZ i den
  return (re,im)

def evaluateTerm (a : Kernel) (x : ℤ) (r : Row) (p : Bool) (d k : ℕ) : Count VecZ := do
  let (i,u) ← position r k
  let v ← phase a x i u
  let q ← if d = 1 then pure v else square v
  let z := choose a.weights d
  if p then scaledQuotient z q i a.rootN else scaledQuotient z q 1 1

structure Packet where
  data : Series.Packet
  reads : ℕ
  ops : ℕ

-- The two columns of either tail use 16 reads. One scale is selected.
-- ops counts the integer arithmetic after the index has been chosen.
def fetch (a : Kernel) (N : ℕ) (x : ℤ) (m : ℕ) (r : Row) (p : Bool) (d : ℕ)
    (T : Series.Tables) : Packet :=
  let q := Series.request N x m r
  let u := Series.pair T q.left
  let v := Series.pair T q.right
  let t := (evaluateTerm a x r p d q.atTerm).run 0
  ⟨⟨q,u.data,t.1,v.data⟩,u.reads+v.reads+1,t.2⟩

end Center
namespace Level
open Series (Counted)
structure RowTables where
  first : Series.Tables
  second : Series.Tables
  powers : Powers
  kernel : Center.Kernel

structure RowData where
  first : Series.Packet
  second : Series.Packet
  powers : Array ℕ
  centerOps : ℕ

def getRow (N : ℕ) (x : ℤ) (m : ℕ) (r : Row) (p : Bool) (d : ℕ) (T : RowTables) :=
  let v := Center.fetch T.kernel N x m r p 1 T.first
  let z := Center.fetch T.kernel N x m r p 2 T.second
  let u := takePowers T.powers r.last d
  Counted.mk (RowData.mk v.data z.data u.data (v.ops+z.ops)) (v.reads+z.reads+u.reads)

inductive RowOutput where
  | empty
  | one (i : ℕ)
  | row (r : Row) (v : RowData)

def execute (N s d : ℕ) (p : Bool) (T : RowTables) : Job → Counted RowOutput
  | .empty => ⟨.empty,0⟩
  | .one i => ⟨.one i,0⟩
  | .row r =>
    let v := getRow N s (denominator N) r p d T
    ⟨.row r v.data,v.reads⟩

structure RowsOut where
  high : RowOutput
  mid : RowOutput
  low : RowOutput
  tail : RowOutput

def serve (N s d e : ℕ) (p : Bool) (T : RowTables) :
    Option Bundle → Counted (Option (Bundle × RowsOut))
  | none => ⟨none,0⟩
  | some z =>
    let f := execute N s d p T
    let a := f (partJob N s (width N 4) z.high)
    let m := f (partJob N s (width N 3) z.mid)
    let v := f (partJob N s (width N 2) z.low)
    let t := f (leafJob N s e z.tail)
    ⟨some (z,⟨a.data,m.data,v.data,t.data⟩),a.reads+m.reads+v.reads+t.reads⟩

end Level
end Rectangles.Analysis.Digits.Fast
