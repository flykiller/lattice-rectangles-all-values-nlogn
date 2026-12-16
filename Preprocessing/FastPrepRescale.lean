import FastPrepSearchAccess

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
namespace Frame
variable {W : World α} {U : World β} {q : β → α} {xs ys : α → List ℤ}


variable {A : α → Array γ} {e : Codec γ}

theorem Builds.rescale (h : X.Builds v t) (k : ℕ)
    (ht : ∀ x, X.Sound x → t x ≤ k*r x) : X.Builds v r := by
  obtain ⟨z,L,C,h⟩ := h
  refine ⟨SeriesWork.allow z k,L,C,?_⟩
  intro x hs hl w a c s M hc g hr hm
  obtain ⟨u,T,i,hi,hu,hy,hz⟩ := h x hs hl hc g hr hm
  refine ⟨u,T,i,hi,?_,hy,hz⟩
  apply (hu.trans (Nat.mul_le_mul_left _ (ht x hs))).trans
  rw [← Nat.mul_assoc,Nat.mul_comm _ k]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ k))

theorem Writer.rescale (h : Writer W xs t) (k : ℕ)
    (ht : ∀ x, 2^32 ≤ W.N x → t x ≤ k*r x) : Writer W xs r := by
  refine ⟨h.length,?_⟩
  intro β Y q p v l
  exact Builds.rescale (h.put v l) k (fun y hy ↦ ht _ (by rw [← v.size]; exact hy.large))

theorem Emits.rescale (h : Emits W xs t) (k : ℕ)
    (ht : ∀ x, 2^32 ≤ W.N x → t x ≤ k*r x) : Emits W xs r := by
  constructor
  intro β Y q p v l b
  exact Builds.rescale (h.put v l b) k (fun y hy ↦ ht _ (by rw [← v.size]; exact hy.large))

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
