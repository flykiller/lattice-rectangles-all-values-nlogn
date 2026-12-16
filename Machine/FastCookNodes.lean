import FastCookPower
import FastPanelInput
import FastPrepPhase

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
open Safe Panel
variable {g : ℕ} {B I J : α → ℕ}

structure Inputs (W : World α) : Prop extends Panel.Inputs W where
  large : ∀ x, 2^32 ≤ W.N x

namespace Inputs
variable (h : Inputs W)
include h

theorem extend (v : Frame.Extends U W q) : Inputs U :=
  ⟨⟨(v.number h.input).eq (fun y ↦ (v.size y).symm),
    (v.number h.root).eq (fun y ↦ congrArg Nat.sqrt (v.size y).symm)⟩,
    fun y ↦ (h.large (q y)).trans_eq (v.size y).symm⟩

theorem angle : Num W.env (fun x ↦ Seeds.radialFactor (W.N x)) :=
  (Num.const 2).mul (((Num.const 2).mul h.digits).add (Num.const 69))

theorem radialInvAt : Generator W (fun x ↦ Digits.radialInv (W.N x)) := by
  refine ⟨Num.const (2^64),fun _ hb => ?_⟩
  apply SeriesWork.digit hb false (number h.angle).val (number ((Num.const 9).mul h.modulus))
  · intro x
    have := (gridAll (W.N x)).1
    omega
  · intro x
    exact Seeds.radialSmall (by have := h.large x;omega)
  · intro x
    exact Seeds.radialPositive _

theorem radialAt (hi : Num (env W) I) :
    Generator W (fun x ↦ Ladder.raise (radialCode (W.N x)) (I x)) := by
  apply Power.generate (h.radialInvAt.inv (Num.const 1)) _ hi
  intro x hx
  exact ⟨_,radialGood' (by omega),Panel.radial _⟩

theorem phaseAt (hi : Num (env W) I) :
    Generator W (fun x ↦ Digits.phase (grid (W.N x)) (I x)) :=
  SeriesWork.phase (number h.modulus) hi (fun x => (gridAll (W.N x)).1)

theorem digitsAt (hi : Num (env W) I) (hj : Num (env W) J) :
    Generator W (fun x ↦ Panel.digits (W.N x) (I x) (J x)) :=
  ((h.radialAt hi).mul (h.phaseAt hj)).mul (h.phaseAt (number h.reverse))

theorem nodeAt (hl : Num W.env (fun x ↦ pitch (W.N x) (t x)))
    (hr : Num W.env (fun x ↦ arcPitch (W.N x) (t x)))
    (hi : Num W.env I) (hj : Num W.env J) :
    Generator W (fun x ↦ node (W.N x) (t x) (I x) (J x)) :=
  h.digitsAt (number (hi.mul hl)) (number (hj.mul hr))

theorem coarseNode (hi : Num W.env I) (hj : Num W.env J) :
    Generator W (fun x ↦ node (W.N x) (coarse (W.N x)) (I x) (J x)) :=
  h.nodeAt h.coarseStride h.coarseArc hi hj

theorem fineNode (hi : Num W.env I) (hj : Num W.env J) :
    Generator W (fun x ↦ node (W.N x) (fine (W.N x)) (I x) (J x)) :=
  h.nodeAt h.fineStride h.fineArc hi hj

end Inputs
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
