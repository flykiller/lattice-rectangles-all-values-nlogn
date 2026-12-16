import FastLedgerConvolveParams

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
namespace Convolve
open Line.ZTransform Strand Ledger.Axes
variable {d' e' r l b H A : ℕ} {dir : Bool}
variable {J : α → Job}

structure Sound (D : Job) : Prop where
  left : Axes.Safe D.shape.size D.work D.left.start
  right : Axes.Safe D.shape.size D.work D.right.start

theorem sound {D : Job}
    (hu : ∀ i < D.shape.size, ∃ z, Good (D.first i) z ∧ (D.first i).bound ≤ D.a)
    (hv : ∀ i < D.shape.size, ∃ z, Good (D.second i) z ∧ (D.second i).bound ≤ D.b) :
    Sound D := by
  constructor
  · intro i hi
    obtain ⟨_,hg,hb⟩ := hu i hi
    change ‖unpack D.work ((D.first i).eval D.work)‖ ≤ ((D.a+1:ℕ):ℝ)
    rw [Nat.cast_add,Nat.cast_one]
    exact (hg.approxNorm _).trans (add_le_add_left (Nat.cast_le.mpr hb) _)
  · intro i hi
    obtain ⟨_,hg,hb⟩ := hv i hi
    change ‖unpack D.work ((D.second i).eval D.work)‖ ≤ ((D.b+1:ℕ):ℝ)
    rw [Nat.cast_add,Nat.cast_one]
    exact (hg.approxNorm _).trans (add_le_add_left (Nat.cast_le.mpr hb) _)

theorem finalBound {B : Task} (h : Axes.Safe B.span B.bits B.start) (hp : 0 < B.span)
    (hi : i < B.span) :
    ‖unpack B.bits ((B.layer false B.steps).vec i)‖ ≤ (grow B.shape B.amp:ℝ) := by
  have he := Axes.safe hp h false (le_refl B.steps) i hi
  rwa [show (B.layer false B.steps).amp = grow B.shape B.amp by
    rw [Task.terminal,(controls ..).2];rfl] at he

theorem Sound.inverse {D : Job} (h : Sound D) (hp : 0 < D.shape.size) :
    Axes.Safe D.shape.size D.work D.inverse.start := by
  intro i hi
  let u := (D.left.layer false D.left.steps).vec i
  let v := (D.right.layer false D.right.steps).vec i
  have hl : ‖unpack D.work u‖ ≤ (grow D.shape (D.a+1):ℝ) := finalBound (B:=D.left) h.left hp hi
  have hr : ‖unpack D.work v‖ ≤ (grow D.shape (D.b+1):ℝ) := finalBound (B:=D.right) h.right hp hi
  have he := norm_sub_le_norm_sub_add_norm_sub (unpack D.work (Tensor.cross D.work u v))
    (unpack D.work u * unpack D.work v) 0
  rw [sub_zero,sub_zero,norm_mul] at he
  change ‖unpack D.work (Tensor.cross D.work u v)‖ ≤ (D.amplitude:ℝ)
  rw [Job.amplitude,Nat.cast_add,Nat.cast_mul,Nat.cast_one,add_comm]
  exact he.trans (add_le_add ((crossError _ _ _).trans (stepSmall _))
    (mul_le_mul hl hr (norm_nonneg _) (by positivity)))

end Convolve
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
