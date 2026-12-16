import FastSliceCore
import SharedPermutation

namespace Rectangles.Analysis
namespace Line.Nodal
-- All fields are independent of the frame key and kernel coefficients.
structure Address where
  code : OrderCode
  first : ℕ
  stop : ℕ

end Line.Nodal

namespace Digits.Fast
open Line Line.Fixed
namespace Box
structure Block where
  order : Array VecZ
  ranks : Array ℕ
  reserved : Array VecZ
  sums : Array (Array VecZ)

def empty : Block := ⟨#[],#[],#[],#[]⟩

end Box

namespace Level
open Series (Counted)
inductive Data where
  | flat (v : Tips)
  | box (c : ChartZ) (q : Nodal.Address × Box.Block)

structure Reduced where
  value : VecZ
  near : Data

structure EndData where
  high : Option Reduced
  mid : Option Reduced
  low : Option Reduced
  tail : Leaf

structure Endpoint where
  high : Option Reduced
  mid : Option Reduced
  low : Option Reduced
  tail : Slice

def narrow (N e t : ℕ) : Option EndData → Counted (Option Endpoint)
  | none => ⟨none,0⟩
  | some a =>
    let v := slice a.tail (e-floorBlock (width N 2) e) t
    ⟨some ⟨a.high,a.mid,a.low,v.data⟩,v.reads⟩

def cornerAt (c : ChartZ) (u : Box.Block) (i : ℕ) : Counted ℕ :=
  let v := Series.get ⟨u.reserved,0⟩ i (0,0)
  ⟨(c.o.1+c.s.a*v.data.1+c.s.b*v.data.2).toNat,v.reads⟩

def corners (c : ChartZ) (h : Nodal.Address) (u : Box.Block) : Counted Tips :=
  let l := Series.get ⟨u.ranks,0⟩ h.first 0
  let r := Series.get ⟨u.ranks,0⟩ h.stop 0
  let n := l.reads+r.reads
  if r.data ≤ l.data then ⟨.empty,n⟩ else
    let x := cornerAt c u l.data
    if r.data = l.data+1 then ⟨.one x.data,n+x.reads⟩ else
      let y := cornerAt c u (l.data+1)
      let z := cornerAt c u (r.data-1)
      ⟨.many x.data y.data z.data,n+x.reads+y.reads+z.reads⟩

def readEnds (h : Nodal.Address) (u : Box.Block) (i : ℕ) : Counted VecZ :=
  let row := Series.get ⟨u.sums,0⟩ i #[]
  let r := Series.get ⟨row.data,0⟩ h.stop (0,0)
  let l := Series.get ⟨row.data,0⟩ h.first (0,0)
  ⟨(r.data.1-l.data.1,r.data.2-l.data.2),row.reads+r.reads+l.reads⟩

def triangle (n : ℕ) (f : ℕ → ℕ → Counted VecZ) :=
  tabulate (fun i => tabulate (f i) (i+1)) n


theorem triangleEq {n i j : ℕ} (f : ℕ → ℕ → Counted VecZ) (hi : i < n) (hj : j < i+1) :
    triangleGet (triangle n f).data i j = (f i j).data := by
  simp only [triangleGet,triangle,tabulateEq _ _ hi,tabulateEq _ _ hj]

def pyramid (n : ℕ) (f : ℕ → ℕ → ℕ → Counted VecZ) :=
  tabulate (fun i => triangle (i+1) (f i)) n


theorem pyramidEq {n i j r : ℕ} (f : ℕ → ℕ → ℕ → Counted VecZ)
    (hi : i < n) (hj : j < i+1) (hr : r < j+1) :
    pyramidGet (pyramid n f).data i j r = (f i j r).data := by
  simp only [pyramidGet,pyramid,tabulateEq _ _ hi,triangleEq _ hj hr]

def stride (q d : ℕ) := 2*(q*q)+d*(d*d)
def singRow (q d a e i j : ℕ) := j + q*i + q*q*e + stride q d*a
def regRow (q d a i j r : ℕ) := 2*(q*q) + (r+d*j+d*d*i) + stride q d*a

def takeAxis (q d : ℕ) (h : Nodal.Address) (u : Box.Block) (a : ℕ) : Counted AxisData :=
  let v := tabulate (fun e => triangle q fun i j => readEnds h u (singRow q d a e i j)) 2
  let z := pyramid d fun i j r => readEnds h u (regRow q d a i j r)
  ⟨⟨v.data,z.data⟩,v.reads+z.reads⟩

def collectAxes (q d : ℕ) (h : Nodal.Address) (u : Box.Block) :=
  tabulate (takeAxis q d h u) 3

def packNear (q d : ℕ) : Data → Counted NearPacket
  | .flat v => ⟨.flat v,0⟩
  | .box c (h,u) =>
    let a := collectAxes q d h u
    let t := corners c h u
    ⟨.box c a.data t.data,a.reads+t.reads⟩

def emitPart (q d : ℕ) : Option Reduced → Counted (Option SmallPart)
  | none => ⟨none,0⟩
  | some z =>
    let t := packNear q d z.near
    ⟨some ⟨z.value,t.data⟩,t.reads⟩

def emit (q d : ℕ) : Option Endpoint → Counted (Option Bundle)
  | none => ⟨none,0⟩
  | some z =>
    let a := emitPart q d z.high
    let b := emitPart q d z.mid
    let c := emitPart q d z.low
    ⟨some ⟨a.data,b.data,c.data,z.tail⟩,a.reads+b.reads+c.reads⟩

end Level
end Digits.Fast
end Rectangles.Analysis
