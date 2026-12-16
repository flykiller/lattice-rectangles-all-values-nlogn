import FastCookSpec

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Cook
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
open Safe Line.ZTransform
namespace Phases

open Numbers

theorem rotation {L : α → ℕ} (ht : Shift W.env t)
    (hl : Num W.env L) (hp : ∀ x, 0 < L x) :
    V (env W) (fun x ↦ Seeds.digit (t x) (Seeds.common (t x)) true (-2) (L x)) := by
  apply SeriesWork.digit (scalar ht.val) true (Z.const (-2)) (number hl) hp _ (fun _ ↦ le_rfl)
  intro x
  have := hp x
  norm_num;omega

theorem forwardProgram (h : Cook.Inputs W) : Spec.Available W forward := by
  have ht := Scale.unitOfLinear (phaseBits h) mainLinear
  refine ⟨size h,ht,?_,ht,rotation ht (size h) (fun _ => MainFFT.lenPos _)⟩
  apply Scale.unitOfLinear (a:=fun N ↦ MainFFT.stages N+0+4) (offset h)
  obtain ⟨k,hk⟩ := mainLinear
  exact ⟨k,fun N hn => (Nat.le_add_left _ _).trans (hk N hn)⟩

theorem guardLinear : BSize.Linear ZTransform.extra := by
  obtain ⟨k,hk⟩ := inverseLinear
  exact ⟨k,fun N hn => (Nat.le_add_left _ _).trans (hk N hn)⟩

theorem inverseProgram (h : Cook.Inputs W) : Spec.Available W inverse := by
  have ht := Scale.unitOfLinear (top h) inverseLinear
  exact ⟨h.modulus,ht,Scale.unitOfLinear (plus h) guardLinear,ht,
    rotation ht h.modulus (fun x ↦ (gridAll (W.N x)).1)⟩

theorem radiusProgram (h : Cook.Inputs W) : Spec.Available W radius := by
  have ht := Scale.unitOfLinear (top h) inverseLinear
  refine ⟨h.input.add (Num.const 1),ht,Scale.unitOfLinear (plus h) guardLinear,?_,
    h.radialInvAt.eval _ (scalar ht.val)⟩
  apply Scale.unitOfLinear (a:=fun N ↦ ZTransform.high N-Safe.levels N)
    ((top h).sub (Numbers.level h))
  obtain ⟨k,hk⟩ := inverseLinear
  exact ⟨k,fun N hn => (Nat.sub_le _ _).trans (hk N hn)⟩

end Phases
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
