import FastLedgerSubtree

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

variable {R : α → Job}

structure Scope (W : World α) (R : α → Job) : Prop where
  depth : Num W.env (fun x ↦ (R x).depth)
  short : Scale.Sized W (fun x ↦ (R x).depth)
  fits : ∃ c, ∀ x, 2^32 ≤ W.N x → ∃ k, k ≤ c*precision (W.N x) ∧ (R x).safe k

namespace Scope

theorem extend (h : Scope W R) (v : Extends U W q) : Scope U (fun y ↦ R (q y)) := by
  obtain ⟨d,hd⟩ := h.short
  obtain ⟨c,hc⟩ := h.fits
  refine ⟨v.number h.depth,⟨d,?_⟩,⟨c,?_⟩⟩ <;> intro y hy <;> rw [v.size] at hy ⊢
  · exact hd _ hy
  · exact hc _ hy

theorem length (h : Scope W R) : Num W.env (fun x ↦ (R x).length) :=
  Scale.shift h.depth h.short

theorem power (h : Scope W R) (hn : Num W.env n) (he : ∀ x, n x ≤ (R x).depth) :
    Num W.env (fun x ↦ 2^n x) := by
  obtain ⟨d,hd⟩ := h.short
  exact Scale.shift hn ⟨d,fun x hx ↦ (he x).trans (hd x hx)⟩

theorem stride (h : Scope W R) (hn : Num W.env n) :
    Num W.env (fun x ↦ (R x).stride (n x)) :=
  h.power (h.depth.sub hn) (fun _ ↦ Nat.sub_le ..)

theorem compact (h : Scope W R) : ∃ C, ∀ x, 2^32 ≤ W.N x → ∀ j ≤ (R x).depth,
    Enclosed (2^(C*precision (W.N x))) (Codec.vecList.pack ((R x).level j)) := by
  obtain ⟨d,hd⟩ := h.short
  obtain ⟨c,hc⟩ := h.fits
  obtain ⟨C,hC⟩ := BSize.cost (BSize.Linear.bit.mul d).power
    ((BSize.Linear.bit.mul c).power.add (LogWidth.fixed 2))
  refine ⟨C,?_⟩
  intro x hx j hj
  obtain ⟨k,hk,hs⟩ := hc x hx
  exact (Job.bound hs hj hk (Nat.pow_le_pow_right (by decide : 0 < 2) (hd x hx))).up (hC _ hx)
end Scope
end Spectrum
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
