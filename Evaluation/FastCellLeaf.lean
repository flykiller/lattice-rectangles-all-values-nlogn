import FastCellHelpers

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N x l : ℕ} 

namespace Cells.Leaf
open Line Line.Fixed Level RegularCount

inductive Arg where
  | sample | base | mesh | radius | bits | width

abbrev F := Formula Arg

def address (b : ℕ) : Arg → ℕ
  | .sample => 9
  | .base => b
  | .mesh => 48
  | .radius => 49
  | .bits => 50
  | .width => 51

def inputs (N x l : ℕ) : Arg → ℤ
  | .sample => x
  | .base => l
  | .mesh => denominator N
  | .radius => Short.radius N
  | .bits => precision N
  | .width => Short.width N

theorem inputBound (hn : 2^32 ≤ N) (hx : x < grid N) (hl : l ≤ N.sqrt) (i : Arg) :
    Width.Small (2*precision N) (inputs N x l i) := by
  have g : CoordData (2*precision N) N x := { largeGrid hn with sample := hx }
  cases i with
  | sample => exact g.index
  | base => exact scalarNat (hl.trans g.root)
  | mesh => exact g.den
  | radius => exact g.rad
  | bits => exact scalarNat ((Nat.le_of_succ_le g.prec).trans Nat.lt_two_pow_self.le)
  | width => exact g.width

def cube : F := ((.input .radius : F) * (.input .radius : F)) * (.input .radius : F)
def horiz (x r : F) : F :=
  let m : F := .input .mesh
  Formula.round ((x-Formula.round x m*m)*r*(Formula.nat 16384)*cube) m
def vert (r : F) : F :=
  Formula.round (((Formula.nat 2 * (.input .bits : F) + Formula.nat 69)*r*(Formula.nat 16384))*cube) (Formula.nat 9 * (.input .mesh : F))

def parts : List F :=
  let x : F := .input .sample
  let l : F := .input .base
  let d : F := .input .width
  let h := horiz (x*l) 1
  let v := vert l
  let q := horiz x d
  let r : F := .input .radius
  [h,v,q,vert d,Formula.clamp (h+Formula.nat 8193*cube),Formula.clamp (v+Formula.nat 16385),
    Formula.clamp (q+Formula.nat 16385*(cube*r*r))]

def values (N x l : ℕ) : List ℤ :=
  let u := Short.key N x (denominator N) l
  [u.1.1,u.1.2,u.2.1,u.2.2,((u.1.1+(8193*Short.radius N^3:ℕ)).toNat:ℤ),
    ((u.1.2+16385).toNat:ℤ),((u.2.1+(16385*Short.radius N^5:ℕ)).toNat:ℤ)]

theorem evalParts (N x l : ℕ) :
    parts.map (Formula.eval (inputs N x l)) = values N x l := by
  have hm : (denominator N:ℤ) = Short.modulus N := by simp [denominator,Short.modulus]
  have hr (z : ℤ) : z^3 = z*z*z := by ring
  have hr' (z : ℤ) : z^5 = z*z*z*z*z := by ring
  simp [parts,horiz,vert,cube,inputs,values,Short.key,Short.vertical,Short.horizontal,
    precision,hr,hr',hm]

theorem validParts (N x l : ℕ) : Batch.valid (inputs N x l) parts := by
  simp [Batch.valid,parts,horiz,vert,cube,inputs]
  unfold denominator
  positivity

theorem room : 52 + Batch.depth parts ≤ 2^32 := by decide

end Cells.Leaf

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
