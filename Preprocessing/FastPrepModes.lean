import FastPrepWritten

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 90000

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


variable {w p : Bool}

theorem shiftFields (h : Adjusted (env W) W.N w p) :
    Frame.Values W (fun x ↦ (Codec.shiftFields w p).pack (W.N x)) := by
  have a := (Frame.Values.single h.unit.val).join (Frame.Values.single h.rotation.val)
  have b := (Frame.Values.single h.regular.val).join (Frame.Values.single h.fields.val)
  exact a.join b

theorem varying (hn : Num W.env W.N) (h : Adjusted (env W) W.N w p) :
    Frame.Values W (fun x ↦ (Codec.varying w p).pack (W.N x)) := by
  obtain ⟨_,r,f⟩ := h.units
  have hs := (shiftFields h).join (Samples.column hn w)
  have hr := basisAt (b := fun N ↦ regDigitsAt N w) r
  have hf := basisAt (b := fun N ↦ fieldDigitsAt N w p) f
  have hc := centerAt (b := fun N ↦ fieldDigitsAt N w p) f hn
  exact (hs.join hr).join (hf.join hc)

theorem suppliedCommon (hr : X.HasRoot) (hn : ∀ x, X.Sound x → divisionSpace (X.N x) ≤ n x)
    (loc : X.Located n (fun x ↦ (Codec.commonFields.pack (X.N x)).length))
    (h : Shift (env (X.before n)) (fun x ↦ rotationDigits (X.N x))) :
    X.Supplies n Codec.commonFields X.N (fun x ↦ precision (X.N x)) :=
  ⟨commonReady hr hn loc h,loc.writtenView (f' := id) BSize.shared⟩

theorem suppliedMode (loc : X.Located n (fun x ↦ ((Codec.varying w p).pack (X.N x)).length))
    (h : Adjusted (env (X.before n)) X.N w p) :
    X.Supplies n (Codec.varying w p) X.N (fun x ↦ precision (X.N x)) :=
  Frame.Values.supply (f' := id) (varying (X.beforeInput n) h) loc (BSize.perMode w p)

end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
