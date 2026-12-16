import FastPrepTallyData

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}

set_option maxHeartbeats 188000
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits
  regDigitsAt fieldDigitsAt

namespace Tallies
open Cells.Setup.Frame Frame.Buffer Tapes Nodal
variable {w' p' : Bool}

noncomputable def initial := Codec.headerFields.both Codec.commonFields

theorem initialBound : Tapes.Bound initial :=
  (Tapes.ofWidth Frame.headerLength BSize.header).both (Tapes.ofWidth sharedWidth BSize.shared)

theorem modeBound (w p : Bool) : Tapes.Bound (Codec.varying w p) :=
  Tapes.ofWidth (modeWidth w p) (BSize.perMode w p)

theorem fixed {e : Codec ℕ} (a : Values W (fun x ↦ e.pack (W.N x))) :
    Makes W e :=
  a.writer.emit.bound (fun _ hx ↦ Nat.le_mul_of_pos_left _ (by omega))

theorem Data.rotation (h : Data W) :
    Shift (env W) (fun x ↦ rotationDigits (W.N x)) := by
  have t := (h.caps false false).rotation
  have a : Shift (env W) (fun x ↦ coeffBits (W.N x)) := Node.move (Scale.coeffUnit h.input)
  have hs := ((a.add (Shift.const 7)).add (Shift.const 1)).add (extraShift t)
  exact hs.val.eq (by intro; simp only [turnDigits])

theorem Data.adjusted (h : Data W) (w p : Bool) : Adjusted (env W) W.N w p := by
  have t := h.caps w p
  exact ⟨Node.move (Scale.coeffUnit h.input),extraShift t.rotation,
    extraShift t.regular,extraShift t.fields⟩

theorem Data.initialMake (h : Data W) : Makes W initial :=
  fixed ((Frame.header h.input h.root).computed.both (commonFields h.input h.root h.rotation))

theorem Data.modeMake (h : Data W) (w p : Bool) : Makes W (Codec.varying w p) :=
  fixed (varying h.input (h.adjusted w p))

end Tallies
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
