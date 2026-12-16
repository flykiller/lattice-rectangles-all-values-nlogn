import FastPrepRoots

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


theorem commonFields (hn : Num W.env W.N) (hr : Num W.env (fun x ↦ (W.N x).sqrt))
    (h : Shift (env W) (fun x ↦ rotationDigits (W.N x))) :
    Frame.Values W (fun x ↦ Codec.commonFields.pack (W.N x)) := by
  have a := (Scale.scales hn hr).computed
  have b := (Scale.pointScales hn hr).computed
  exact a.join (b.join ((rootsAt h).join (centerAt h hn)))

theorem commonReady (hr : X.HasRoot) (hn : ∀ x, X.Sound x → divisionSpace (X.N x) ≤ n x)
    (loc : X.Located n (fun x ↦ (Codec.commonFields.pack (X.N x)).length))
    (h : Shift (env (X.before n)) (fun x ↦ rotationDigits (X.N x))) :
    X.Saves n (fun x ↦ Codec.commonFields.pack (X.N x)) (fun x ↦ precision (X.N x)) :=
  (commonFields (W := X.before n) (X.beforeInput n) (hr.atDirectory hn) h).save loc

theorem basisLength (b : ℕ → ℕ) :
    Frame.FixedWidth (Codec.basisAt b) (orders+orders*2+1+2+1) := by
  intro N
  rw [Codec.basisAt,Initial.bothLength]
  have t := Frame.FixedWidth.vec.fixed orders
  rw [show ((Codec.rootsAt b).pack N).length = orders+orders*2+1 from
    t (fun i ↦ (Interp.roots orders (b N))[i.val]'i.isLt)]
  rfl

end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
