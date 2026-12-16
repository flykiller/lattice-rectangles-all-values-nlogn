import FastPrepAssemblyPrior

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


namespace Tapes
open Cells.Setup.Frame
variable {d e : Codec ℕ} {a' : Codec γ} {f' : ℕ → γ}

theorem Bound.transfer (h : Bound d) (eq : ∀ N, d.pack N = e.pack N) : Bound e := by
  obtain ⟨m,⟨B,hb,g⟩,K,u⟩ := h
  refine ⟨?_,⟨B,hb,?_⟩,K,?_⟩
  · intro α W n x t
    exact (m (t.eq (B := fun y ↦ d.pack (x y)) (fun y ↦ (eq (x y)).symm))).eq
      (fun y ↦ congrArg List.length (eq (x y)))
  · intro N hn
    rw [← eq]
    exact g N hn
  · intro N hn
    rw [← eq]
    exact u N hn

theorem Makes.transfer (h : Makes W d) (eq : ∀ N, d.pack N = e.pack N) :
    Makes W e := Emits.eq h (fun x ↦ eq (W.N x))

theorem Bound.positive (d e : Codec ℕ) (N : ℕ) : 0 < ((d.both e).pack N).length :=
  Nat.succ_pos _

end Tapes
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
