import FastLedgerConvolveRun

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

theorem groupSound (hk : 0 < k) {f g : Poles.U k → Digits.Code} (H : ℕ)
    (h : ∀ u, ∃ z, Good (f u) z) (v : ∀ u, ∃ z, Good (g u) z) :
    Sound (group hk (Tensor.total f) (Tensor.total g) H f g) := by
  refine sound ?_ ?_
  · intro i _
    obtain ⟨z,hz⟩ := h (Machine.Mixed.read (Machine.Mixed.tables hk) i)
    exact ⟨z,hz,Tensor.leTotal hk f _⟩
  · intro i _
    obtain ⟨z,hz⟩ := v (Machine.Mixed.read (Machine.Mixed.tables hk) i)
    exact ⟨z,hz,Tensor.leTotal hk g _⟩

theorem batch (h : Ready W J) (hp : ∀ x, 0 < p x)
    (he : ∀ x, (J x).shape = (Machine.Mixed.radix (hp x)).shape)
    (hl : ∀ x, p x < Group.Factors.span (W.N x)) :
    Issued W (fun x ↦ recipe.pack (page (J x)))
      (fun x ↦ 24016*((p x).totient*precision (W.N x))) ∧
    (∀ x, (recipe.pack (page (J x))).length = 2145*(p x).totient+69) ∧
    (∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Packed U recipe (fun y ↦ page (J (q y))) → Num U.env i →
      V U.env (fun y ↦ load (J (q y)).result (i y))) := by
  have hs (x : α) : (J x).shape.size = (p x).totient := by
    rw [he x,Machine.Mixed.sizeEq (hp x)]
  refine ⟨h.run.bound ?_,fun x ↦ by rw [pageSize,hs],fun _ a hi ↦ output a hi⟩
  intro x hx
  obtain ⟨_,_,_,_,hP⟩ := Group.Factors.limits hx
  rw [← hs]
  apply pageTime _ _ (precisionPos _) (h.board.positive _)
  · rw [hs]
    exact (Nat.log_le_clog _ _).trans ((Nat.clog_mono_right _
      ((Nat.totient_le _).trans (hl x).le)).trans hP)
  · rw [he]
    exact (Group.Combine.numBound (hp x)).trans
      (Nat.add_le_add_right ((Group.Factors.arityLe (hl x)).trans hP) _)

end Convolve
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
