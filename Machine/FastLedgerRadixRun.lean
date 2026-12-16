import FastLedgerRadix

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
namespace Spectrum
open Line.ZTransform

variable {xs ys : α → List ℤ} {R : α → Job}

theorem mergeBound (hx : Limited W xs) (hy : Limited W ys) :
    Limited W (fun x ↦ World.join (xs x) (ys x)) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  obtain ⟨d,hd⟩ := ((BSize.Linear.bit.mul a).power.add
    (BSize.Linear.bit.mul b).power).add (LogWidth.fixed 1)
  exact ⟨d,fun x h ↦ ((ha x h).joined (hb x h)).up (hd _ h)⟩

theorem Scope.small (h : Scope W R) : Limited W (fun x ↦ layout.pack (R x)) := by
  have ha : Limited W (fun x ↦ Codec.vecList.pack (R x).output) := by
    obtain ⟨c,hc⟩ := h.compact
    exact ⟨c,fun x hx ↦ by dsimp only; rw [← Job.final]; exact hc x hx _ le_rfl⟩
  have hu : Limited W (fun x ↦ Codec.unsigned.pack (R x).depth) := by
    obtain ⟨d,hd⟩ := h.short
    refine ⟨d,?_⟩
    intro x hx
    apply Enclosed.single (z:=((R x).depth : ℤ))
    · rw [Int.natAbs_natCast]
      exact (hd x hx).trans Nat.lt_two_pow_self.le
    · exact Nat.one_le_pow _ _ (by decide)
  exact mergeBound hu (mergeBound ha ha)

theorem run {R : α → Job} (h : Access W R) :
    Writer W (fun x ↦ layout.pack (R x)) (fun x ↦ 17*(R x).length*((R x).depth+1)) ∧
    Limited W (fun x ↦ layout.pack (R x)) ∧
    (∀ x, (layout.pack (R x)).length = 6*(R x).length+5) ∧
    (∀ {β : Type} {U : World β} {q : β → α}, Extends U W q →
      Packed U layout (fun y ↦ R (q y)) → Packed U Codec.vecList (fun y ↦ (R (q y)).output)) :=
  ⟨h.program,h.small,fun _ ↦ space _,fun _ g ↦ done g⟩

end Spectrum
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
