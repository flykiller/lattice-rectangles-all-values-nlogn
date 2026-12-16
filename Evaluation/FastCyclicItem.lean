import FastCyclicInverse
import FastDirectionSpec
namespace Rectangles.Analysis.Digits.Fast.CyclicRow
open Line Line.Fixed Safe Far Finset 
open Nodal (orders)
open scoped ComplexConjugate IntermediateField
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
variable {N n i j k d b m a : ℕ}


def item (n N D d : ℕ) (u : PairZ) :=
  if keep n D u then
    if d = 1 then reciprocal n N D u else reciprocal n N (D^2) (square u)
  else Parts.integer 0

theorem itemEq {u : PairZ} {z : ℂ} {D : ℕ} (N : ℕ)
    (hd : d = 1 ∨ d = 2) (hD : 0 < D) (h : Rep orders D u z) :
    Series.val (item orders N D d u) =
      if 1/4 ≤ ‖z‖ then Nodal.reciprocal (growthR N) (2*orders) (z^d) else 0 := by
  simp only [item,keepEq Fixed.sizePos hD h]
  split
  · rename_i hz
    rcases hd with rfl|rfl
    · rw [ite_eq_left rfl,pow_one,reciprocalEq N hD h (by linarith)]
    · rw [ite_eq_right (by decide : (2:ℕ) ≠ 1)]
      exact reciprocalEq N (pow_pos hD _) h.squareEq (by rw [norm_pow]; nlinarith)
  · rw [Parts.integerEq,Int.cast_zero]

def sample (n N a i j d k t : ℕ) :=
  item n N (denom N) d (coord n N a i j k t)

def encodeAt (n N k : ℕ) (p : Bool) (x : Series.Fraction) :=
  Catalogue.encodeQ (Catalogue.rowWidth n N)
    (Parts.timesQ (Parts.integer (if p then k else 1)) x)

theorem sampleEq (N a i j k : ℕ) (t : Fin orders) (hd : d = 1 ∨ d = 2) (p : Bool) :
    encodeAt orders N k p (sample orders N a i j d k t.val) =
      encode (Words.rowBits N) (Words.rowCell N a i j d p t k) := by
  rw [encodeAt,Catalogue.encodeQEq,Catalogue.rowWidthEq,Parts.timesQEq,Parts.integerEq,
    sample,itemEq N hd (denomPos N) (coordEq N a i j k t)]
  cases p <;> simp only [Words.rowCell,Nodal.item,ite_true,ite_false,Bool.false_eq_true,
    Int.cast_natCast,Int.cast_one]

