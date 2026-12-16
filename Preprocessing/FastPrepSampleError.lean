import FastPrepSamples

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

theorem error (w : Bool) (N : ℕ) (i : Fin orders) :
    ‖unpack (Catalogue.sampleWidth orders N) (nodeSamples orders N w i) -
      sampleTarget w (samplePoint orders N i.val)‖ ≤ stepSize (Catalogue.sampleWidth orders N) := by
  let b := Catalogue.sampleWidth orders N
  rw [nodeSamples,RegData.sample]
  exact LeafBank.probeBound (RegularCount.sampleGood (Nat.zero_lt_of_lt i.isLt) N i.val w) b
    (k := b+16) (by omega)

theorem certified (h : Num W.env W.N) (w : Bool) (i : Fin orders) :
    let v := fun x ↦ nodeSamples orders (W.N x) w i
    Computes W (fun x ↦ (v x).1) ∧ Computes W (fun x ↦ (v x).2) ∧
      ∀ x, ‖unpack (Catalogue.sampleWidth orders (W.N x)) (v x) -
        sampleTarget w (samplePoint orders (W.N x) i.val)‖ ≤
          stepSize (Catalogue.sampleWidth orders (W.N x)) := by
  have t := values h w i
  exact ⟨realize t.re,realize t.im,fun x ↦ error w _ i⟩

end Samples
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
