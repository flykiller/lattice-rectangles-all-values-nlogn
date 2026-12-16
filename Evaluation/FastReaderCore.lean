import FastReaderTypes
import FastFarCore
import FastRowCode

namespace Rectangles.Analysis.Digits.Fast
open Line Line.Fixed
namespace Box
open Build
abbrev Rows := Plane (Block × Block)
structure PageZ where
  directions : Array VecZ
  pages : Family Rows
abbrev Store := Plane PageZ

def key (N : ℕ) (x : ℤ) (m : ℕ) (C : ChartZ) : Build.Key :=
  let v := axisA N x m C
  (snap N (axis N x m C.o.1 C.o.2 1) v,snap N (axis N x m C.s.b C.k C.s.B) v)

end Box

namespace Transfer
def cell (N t m : ℕ) := t*(16*N.sqrt*m) / (2^Nat.clog 2 ((3*N+1)/2+1))

end Transfer

namespace Level
open Transfer
open Series (Counted)
abbrev RowZ := Array Pile
abbrev BankZ := Array RowZ

structure Layers where
  high : BankZ
  mid : BankZ
  low : BankZ

-- Ranks depend on the projection, not on the rounded kernel key.
structure Header where
  shape : Build.Shape
  address : Nodal.Address

inductive Plan where
  | flat (v : Tips)
  | box (c : ChartZ) (h g : Header)

abbrev Index := Array (Array Plan)

def atCell (N s d e : ℕ) (H : Index) : Plan :=
  (H.getD (e/d-1) #[]).getD (Transfer.cell N s (localSize N d)) (.flat .empty)

structure Indices where
  high : Index
  mid : Index
  low : Index

def plane {α : Type} (N : ℕ) (a : Counted (Build.Plane α)) (key : VecZ) (fallback : α) :=
  let f := 2^(Nat.clog 2 (N+2)/60)
  let w := 4096*4096+1
  two a (key.1+((4096*32+1)*Short.radius N^2*f:ℕ)).toNat (key.2+(w*(Nat.clog 2 (N+2)+1)*f:ℕ)).toNat fallback

def pageC (T : Box.Store) (z : Build.Shape) :=
  two ⟨T,0⟩ z.1 z.2 ⟨#[],#[]⟩

def fetchC (A : ℕ) (t : Counted Box.Rows) (q : OrderCode) :=
  let v := two t (q.1.1-1).toNat (q.1.2+((A+1:ℕ):ℤ)).toNat (Box.empty,Box.empty)
  Counted.mk (if q.2 then v.data.2 else v.data.1) v.reads

def openBox (N : ℕ) (T : Box.Store) (c : ChartZ) (h : Header) (key : Build.Key) :
    Counted (Nodal.Address × Box.Block) :=
  let a := pageC T h.shape
  let t := plane N (plane N ⟨a.data.pages,a.reads⟩ key.1 #[]) key.2 #[]
  let q := fetchC c.s.A t h.address.code
  ⟨(h.address,q.data),q.reads⟩

def gather (N : ℕ) (T : Box.Store) (x : ℤ) (d : ℕ) : Plan → Counted Data
  | .flat v => ⟨.flat v,0⟩
  | .box c h g =>
    let a := Box.orient N x d c
    let pick := if Box.sq (Box.axisA N x d c) < Box.sq (Box.axisA N x d (transposeZ c)) then g else h
    let res := openBox N T a pick (Box.key N x d a)
    ⟨.box a res.data,res.reads⟩

def access (N : ℕ) (T : Box.Store) (H : Index) (t : BankZ) (s d D e : ℕ) :
    Counted (Option Part) :=
  if e/D*D = e then ⟨none,0⟩ else
    let i := Transfer.cell N s (localSize N d)
    let f := two ⟨t,0⟩ (e/d) i []
    let h := two ⟨H,0⟩ (e/d-1) i (.flat .empty)
    let q := gather N T s (denominator N) h.data
    ⟨some ⟨f.data,q.data⟩,f.reads+h.reads+q.reads⟩

def leaf (N s l : ℕ) (T : Cache) : Counted Leaf :=
  let a := Short.key N s (denominator N) l
  let t := two ⟨T,0⟩ (a.1.1 + (8193*Short.radius N^3 : ℕ)).toNat (a.1.2 + 16385).toNat #[]
  Series.get t (a.2.1 + (16385*Short.radius N^5 : ℕ)).toNat ⟨#[],#[]⟩

structure PreparedZ where
  boxes : Box.Store
  plans : Indices
  layers : Layers
  tails : Cache

def readPrefix (N s : ℕ) (a : PreparedZ) (e : ℕ) : Counted (Option Pieces) :=
  if e = 0 then ⟨none,0⟩ else
    let l := width N 2
    let m := width N 3
    let h := width N 4
    let high := access N a.boxes a.plans.high a.layers.high s h 0 (floorBlock h e)
    let mid := access N a.boxes a.plans.mid a.layers.mid s m h (floorBlock m e)
    let low := access N a.boxes a.plans.low a.layers.low s l m (floorBlock l e)
    let last := leaf N s (floorBlock l e) a.tails
    ⟨some ⟨high.data,mid.data,low.data,last.data⟩,high.reads+mid.reads+low.reads+last.reads⟩

def query (N s : ℕ) (a : PreparedZ) (l r : ℕ) :
    Counted (Option Pieces × Option Pieces) :=
  if l ≤ r then
    let x := readPrefix N s a r
    let y := readPrefix N s a (l-1)
    ⟨(x.data,y.data),x.reads+y.reads⟩
  else ⟨(none,none),0⟩

def extractRange (N s : ℕ) (a : PreparedZ) (l r : ℕ) :=
  let v := query N s a l r
  let x := finish N s v.data.1
  let y := finish N s v.data.2
  Counted.mk (x.data,y.data) (v.reads+x.reads+y.reads)

def withLeaves (N s t : ℕ) (a : PreparedZ) (l r : ℕ) :=
  let v := extractRange N s a l r
  let x := narrow N r t v.data.1
  let y := narrow N (l-1) t v.data.2
  Counted.mk (x.data,y.data) (v.reads+x.reads+y.reads)

def readInterval (N s q d : ℕ) (a : PreparedZ) (l r : ℕ) :=
  let v := withLeaves N s d a l r
  let x := emit q d v.data.1
  let y := emit q d v.data.2
  Counted.mk (x.data,y.data) (v.reads+x.reads+y.reads)

def sampleInterval (N s q d : ℕ) (p : Bool) (a : PreparedZ) (T : RowTables) (l r : ℕ) :=
  let v := readInterval N s q d a l r
  let x := serve N s d r p T v.data.1
  let y := serve N s d (l-1) p T v.data.2
  Counted.mk (x.data,y.data) (v.reads+x.reads+y.reads)

end Level
end Rectangles.Analysis.Digits.Fast
