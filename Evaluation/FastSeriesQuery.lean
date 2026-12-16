import LineRowOrder
import FastFieldCore

namespace Rectangles.Analysis.Digits.Fast.Series
open Line Line.Fixed

def ratio (N : ℕ) (x : ℤ) (m : ℕ) (r : Row) :=
  ratioZ (rawPhase N x m r.start r.base) (rawPhase N x m r.step r.delta)

def closest (f : Fraction) (n : ℕ) := min n (nearest (-f.re) f.den).toNat
def move (f : Fraction) (i : ℕ) : Fraction := ⟨f.re+f.den*i,f.im,f.den⟩

def levelIndex (f : Fraction) :=
  Nat.log 2 ((max f.den (max |f.re| |f.im|))/f.den).toNat

def cellIndex (N a : ℕ) (u D : ℤ) :=
  (nearest (u*128*Short.radius N) (D*2^a)+257*(Short.radius N:ℤ)).toNat

structure Address where
  level : ℕ
  col : ℕ
  row : ℕ
  count : ℕ
  deriving BEq, Repr

def locate (N : ℕ) (f : Fraction) (k : ℕ) : Address :=
  let a := levelIndex f
  ⟨a,cellIndex N a f.re f.den,cellIndex N a f.im f.den,k⟩

abbrev Store := Array (Array (Array (Array Words.Vector)))
structure Tables where
  plain : Store
  weighted : Store

def fetch (T : Store) (a : Address) : Words.Vector :=
  ((((T.getD a.level #[]).getD a.col #[]).getD a.row #[]).getD a.count 0)

structure Tail where
  plain : Words.Vector
  weighted : Words.Vector

structure Request where
  atTerm : ℕ
  offset : Fraction
  left : Address
  right : Address

def request (N : ℕ) (x : ℤ) (m : ℕ) (r : Row) : Request :=
  let f := ratio N x m r
  let k := closest f r.last
  let z := move f k
  ⟨k,z,locate N (opposite z) k,locate N z (r.last-k)⟩

-- Charge each getD separately, including reads of an empty array.


def query (T : Store) (a : Address) : Counted Words.Vector :=
  let plane := get ⟨T,0⟩ a.level #[]
  let col := get plane a.col #[]
  let row := get col a.row #[]
  get row a.count 0

def pair (T : Tables) (a : Address) : Counted Tail :=
  let u := query T.plain a
  let v := query T.weighted a
  ⟨⟨u.data,v.data⟩,u.reads+v.reads⟩

structure Packet where
  key : Request
  left : Tail
  term : VecZ
  right : Tail

end Rectangles.Analysis.Digits.Fast.Series
