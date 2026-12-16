import FastCellHelpers
import FastJobCore

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N x u l i j k : ℕ} 

namespace Cells.RowRead
open Line Line.Fixed Level RegularCount

inductive Arg where
  | sample | mesh | bins | origin | first | second | last

abbrev F := Formula Arg

def addr : Arg → ℕ
  | .sample => 9
  | .mesh => 48
  | .bins => 63
  | .origin => 64
  | .first => 65
  | .second => 66
  | .last => 67

def inputs (N x u l i j k : ℕ) : Arg → ℤ
  | .sample => x
  | .mesh => denominator N
  | .bins => Strip.cellCount N u
  | .origin => l
  | .first => i
  | .second => j
  | .last => k

structure Bounds (N x u l i j k : ℕ) : Prop where
  size : 2^32 ≤ N
  sample : x < grid N
  window : 0 < u
  cap : u ≤ 2*N.sqrt
  lt : i < j
  le : j ≤ k
  upper : l+k ≤ N.sqrt

theorem captured (hn : 2^32 ≤ N) (hx : x < grid N) (hu : 0 < u) (hb : u ≤ 2*N.sqrt)
    {S : Finset ℕ} (ht : captures S l (.many i j k)) (hs : ∀ a ∈ S, a ≤ N.sqrt) :
    Bounds N x u l i j k := by
  change Extremes S (l+i) (l+j) (l+k) at ht
  exact ⟨hn,hx,hu,hb,Nat.lt_of_add_lt_add_left ht.lt,
    Nat.le_of_add_le_add_left (ht.bounds _ ht.next).2,hs _ ht.hi⟩

theorem bounded (h : Bounds N x u l i j k) (t : Arg) :
    Width.Small (2*precision N) (inputs N x u l i j k t) := by
  have g : CoordData (2*precision N) N x := { largeGrid h.size with sample := h.sample }
  have hk := h.upper.trans g.root
  have h1 := h.lt
  have h2 := h.le
  cases t with
  | sample => exact g.index
  | mesh => exact g.den
  | origin => exact scalarNat (by omega : l ≤ 2^(2*precision N))
  | first => exact scalarNat (by omega : i ≤ 2^(2*precision N))
  | second => exact scalarNat (by omega : j ≤ 2^(2*precision N))
  | last => exact scalarNat (by omega : k ≤ 2^(2*precision N))
  | bins =>
    have hq : 16*N.sqrt*u ≤ 32*N := by
      calc
        _ ≤ 16*N.sqrt*(2*N.sqrt) := Nat.mul_le_mul_left _ h.cap
        _ = 32*N.sqrt^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le' N)
    have ht : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide) _
    have hr := g.room
    have hc : 32*N ≤ 2^(2*precision N) := by
      rw [two_mul,pow_add]
      exact Nat.mul_le_mul (show 2^5 ≤ 2^precision N from
        Nat.pow_le_pow_right (by decide) (by omega)) (by omega)
    simpa [inputs,Strip.cellCount] using scalarNat (hq.trans hc)

def terms (cell : Bool) : List F :=
  let v : F := .input .sample
  let m : F := .input .mesh
  let n : F := .input .bins
  let o : F := .input .origin
  let a := o + .input .first
  let b := o + .input .second
  let z := o + .input .last
  let num := if cell then Formula.nat 2 * Formula.quot (v*n) m + 1 else v
  let den := if cell then Formula.nat 2 * n else m
  let p := Formula.round (num*a) den
  [a,b-a,Formula.quot (z-a) (b-a),p,Formula.round (num*b) den-p]

def row (N x u l i j k : ℕ) (cell : Bool) : Row :=
  makeRow (if cell then Strip.slopeNum N x u else x)
    (if cell then Strip.scale N u else denominator N) (l+i) (l+j) (l+k)

def values (r : Row) : List ℤ := [(r.start:ℤ),r.step,r.last,r.base,r.delta]

theorem evaluated (h : Bounds N x u l i j k) (cell : Bool) :
    (terms cell).map (Formula.eval (inputs N x u l i j k)) =
      values (row N x u l i j k cell) := by
  have hb : l+i ≤ l+j := Nat.add_le_add_left h.lt.le _
  have hz : l+i ≤ l+k := hb.trans (Nat.add_le_add_left h.le _)
  have hm : (denominator N:ℤ) = Short.modulus N := by simp [denominator,Short.modulus]
  cases cell <;> simp [terms,inputs,values,row,makeRow,Strip.slopeNum,Strip.scale,
    Int.natCast_sub hb,Int.natCast_sub hz,hm]

theorem valid (h : Bounds N x u l i j k) (cell : Bool) :
    Batch.valid (inputs N x u l i j k) (terms cell) := by
  have hd : 0 < denominator N := by unfold denominator; positivity
  have hu := h.window
  have hn : 0 < N.sqrt := by have := h.cap; omega
  have hb : 0 < Strip.cellCount N u := by unfold Strip.cellCount; positivity
  have hi := h.lt
  cases cell <;> simp [Batch.valid,terms,inputs,hd] <;> omega

end Cells.RowRead
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
