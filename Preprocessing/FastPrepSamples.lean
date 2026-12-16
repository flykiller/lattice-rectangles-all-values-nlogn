import FastPrepExponential
import FastOperand

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 85000

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


variable {d : α → ℕ} {u' v' : α → Digits.Code} {z : α → ℂ}
open Line.ZTransform


open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits
  regDigitsAt fieldDigitsAt


namespace Samples
attribute [local irreducible] LeafBank.expCode LeafBank.scaleDepth RegData.sample

theorem point (h : Num W.env W.N) (i : Fin orders) :
    Generator W (fun x ↦ RegData.point orders (W.N x) i.val) := by
  have t := phase (W := W) (Num.const orders) (Num.const i.val)
    (fun _ ↦ Nat.zero_lt_of_lt i.isLt)
  exact t.divide ((Num.const 16).mul (number (Scale.radius h)))

theorem remainder (h : Num W.env W.N) (i : Fin orders) (w : Bool) :
    Generator W (fun x ↦ RegData.remainder orders (W.N x) w i.val) := by
  have t := point h i
  have v := t.exponential (fun x ↦ RegData.pointGood (W.N x) i)
    (fun x ↦ WidthProof.regDepth (W.N x) i)
  have m : Num (env W) (fun x ↦ RegData.denom (W.N x)) :=
    (Num.const 16).mul (number (Scale.radius h))
  have g := t.inv m
  have q := (Num.const 2).mul m
  cases w
  · exact ((v.geom q).add g).eq (by intro; simp only [RegData.remainder,Bool.false_eq_true,ite_false])
  · exact ((v.moment q).sub (g.mul g)).eq (by intro; simp only [RegData.remainder,ite_true])

theorem sample (h : Num W.env W.N) (i : Fin orders) (w : Bool) :
    V (env W) (fun x ↦ RegData.sample orders (W.N x) w i.val) := by
  have t := Scale.unitOfLinear (Scale.sample h orders) BSize.scaleFields.2.2
  have b : Shift (env W) (fun x ↦ Catalogue.sampleWidth orders (W.N x)) := scalar t.val
  exact ((remainder h i w).probe b (b.add (Shift.const 16))).eq
    (by intro; rw [RegData.sample])

theorem values (h : Num W.env W.N) (w : Bool) :
    ∀ i, V (env W) (fun x ↦ nodeSamples orders (W.N x) w i) :=
  fun i ↦ (sample h i w).eq (by intro; rw [nodeSamples])

theorem column (h : Num W.env W.N) (w : Bool) :
    Frame.Values W (fun x ↦ Codec.column.pack (nodeSamples orders (W.N x) w)) :=
  Frame.Values.column (values h w)

end Samples
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
