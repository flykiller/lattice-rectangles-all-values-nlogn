import FastPrepModes

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 65000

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


noncomputable def vectorWords := orders+orders*2+1

theorem columnWidth : Frame.FixedWidth Codec.column vectorWords :=
  Frame.FixedWidth.vec.fixed orders

theorem constantWidth : Frame.FixedWidth Scale.scaleFields 7 := fun _ ↦ rfl
theorem pointWidth : Frame.FixedWidth Codec.pointFields 7 := fun _ ↦ rfl

theorem centerWidth (b : ℕ → ℕ) : Frame.FixedWidth (Codec.centerAt b) 6 := fun _ ↦ rfl

theorem rootWidth (b : ℕ → ℕ) : Frame.FixedWidth (Codec.rootsAt b) vectorWords :=
  columnWidth.via (fun n (i : Fin orders) ↦ (Interp.roots orders (b n))[i.val]'i.isLt)

theorem shiftWidth (w p : Bool) : Frame.FixedWidth (Codec.shiftFields w p) 7 := fun _ ↦ rfl

theorem sharedWidth : Frame.FixedWidth Codec.commonFields (vectorWords+23) := by
  intro N
  change ((Scale.scaleFields.both (Codec.pointFields.both
    ((Codec.rootsAt rotationDigits).both (Codec.centerAt rotationDigits)))).pack N).length = _
  rw [Initial.bothLength,constantWidth,Initial.bothLength,pointWidth,Initial.bothLength,
    rootWidth,centerWidth]
  omega

theorem modeWidth (w p : Bool) : Frame.FixedWidth (Codec.varying w p) (3*vectorWords+23) := by
  intro N
  rw [Codec.varying,Initial.bothLength,Initial.bothLength,Initial.bothLength,
    shiftWidth,basisLength,Initial.bothLength,basisLength,centerWidth]
  have hv : ((Codec.column.via (fun n ↦ nodeSamples orders n w)).pack N).length =
      vectorWords := columnWidth _
  rw [hv]
  unfold vectorWords
  omega

end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
