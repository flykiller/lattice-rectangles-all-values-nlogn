import FastBrushMove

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
namespace Brush
open Ledger Ledger.Strand Safe
open Poles Finset Spread Spread.TwoPass
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}

namespace Cycle
variable {F : Codec γ} {A : α → ℕ → γ} {D : α → ℕ → ℕ} {r : α → ℕ}

theorem narrow (h : Layers.Plan W F n A D) :
    Limited W (fun x ↦ (Layers.bundle F).pack (Layers.result n A x)) := by
  obtain ⟨c,hc⟩ := h.small
  have ha : Limited W (fun x ↦ F.pack (A x (n x))) :=
    ⟨c,fun x hx ↦ hc x hx _ le_rfl⟩
  have hn : Limited W (fun x ↦ Codec.unsigned.pack (n x)) := by
    obtain ⟨d,hd⟩ := Estimate.size h.count
    refine ⟨d,fun x hx ↦ Enclosed.single (z:=(n x:ℤ)) ?_ (Nat.one_le_pow _ _ (by decide))⟩
    rw [Int.natAbs_natCast]
    exact hd x hx
  exact Spectrum.mergeBound hn (Spectrum.mergeBound ha ha)

theorem run (h : Layers.Plan W F n A (fun x _ ↦ r x))
    (start : Emits W (fun x ↦ F.pack (A x 0)) t) :
    Issued W (fun x ↦ (Layers.bundle F).pack (Layers.result n A x))
      (fun x ↦ 2*t x+4+n x*(r x+2*(F.pack (A x 0)).length+4)) :=
  ⟨(h.uniform start).emit,narrow h⟩

end Cycle
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
