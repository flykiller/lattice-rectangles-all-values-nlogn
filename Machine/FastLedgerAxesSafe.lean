import FastLedgerAxesLive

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
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Axes
open Line.ZTransform
variable {d' e' r l b H A u v z : ℕ} {dir : Bool}
open Strand
variable {S : α → Shape} {B : α → Task} {R : α → Layer} {b' : α → ℕ}

def Safe (L H : ℕ) (R : Layer) :=
  ∀ i < L, ‖unpack H (R.vec i)‖ ≤ (R.amp:ℝ)

theorem Safe.advance {R : Layer} (h : Safe L H R) (ht : Tile L R.pitch m) (dir : Bool) :
    Safe L H (Layer.step dir H R m) := by
  intro i hi
  let r := track R.pitch m i
  have hw : Within (.axis m) H R.amp 0 (R.line m r) (fun j ↦ unpack H (R.line m r j)) := by
    refine ⟨fun j ↦ h _ (ht.toCell (ht.toRow hi) j.isLt),?_⟩
    intro j
    simp
  have g := (Tensor.passGood dir hw).bound ⟨_,ht.toColumn i⟩
  simp only [Layer.step,dite_eq_left ht.width]
  exact g

theorem safe {B : Task} (hp : 0 < B.span) (h : Safe B.span B.bits B.start)
    (dir : Bool) (hj : j ≤ B.steps) : Safe B.span B.bits (B.layer dir j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Task.here B dir hj]
    exact (ih (by omega)).advance (tile hp hj dir) dir

structure Given (W : World α) (B : α → Task) : Prop where
  board : Board W (fun x ↦ (B x).shape)
  bits : UnitAt W (fun x ↦ (B x).bits)
  amp : Num W.env (fun x ↦ (B x).amp)
  small : ∀ x, 2^32 ≤ W.N x → Safe (B x).span (B x).bits (B x).start

theorem Given.extend (h : Given W B) (v : Extends U W q) : Given U (fun y ↦ B (q y)) :=
  ⟨h.board.extend v,h.bits.extend v,v.number h.amp,fun y hy ↦ h.small _ (by rw [← v.size];exact hy)⟩

theorem Given.size (h : Given W B) : Num W.env (fun x ↦ (B x).span) := h.board.size
theorem Given.steps (h : Given W B) : Num W.env (fun x ↦ (B x).steps) := h.board.steps

theorem Given.scale (h : Given W B) : Num W.env
    (fun x ↦ (B x).span*(B x).amp+(B x).span*(B x).span) :=
  (h.size.mul h.amp).add (h.size.mul h.size)

end Axes
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
