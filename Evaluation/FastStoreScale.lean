import FastStoreFamily

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N i j k : ℕ} 

namespace Cells.World
open Line Line.Fixed RegularCount Tensor
variable {α β γ : Type} {d : Codec α} {e : Codec β} {v : α} {u : β}
variable {L R B C : ℕ}

namespace BSize
open Codec

def Linear (a : ℕ → ℕ) := ∃ k, ∀ N, 2^32 ≤ N → a N ≤ k * precision N

namespace Linear
variable {a b : ℕ → ℕ}

theorem fixed (i : ℕ) : Linear (fun _ ↦ i) :=
  ⟨i,fun N _ ↦ Nat.le_mul_of_pos_right _ (precisionPos N)⟩

theorem bit : Linear precision := ⟨1,fun _ _ ↦ by rw [Nat.one_mul]⟩

theorem add (h : Linear a) (g : Linear b) : Linear (fun N ↦ a N+b N) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  exact ⟨i+j,fun N hn ↦ by rw [Nat.add_mul]; exact Nat.add_le_add (hi N hn) (hj N hn)⟩

theorem mul (h : Linear a) (i : ℕ) : Linear (fun N ↦ i*a N) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨i*k,fun N hn ↦ by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (hk N hn)⟩

theorem le (h : Linear a) (hb : ∀ N, 2^32 ≤ N → b N ≤ a N) : Linear b := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,fun N hn ↦ (hb N hn).trans (hi N hn)⟩

theorem extraOf (h : LogWidth a) : Linear (fun N ↦ extra (a N)) := by
  obtain ⟨i,hi⟩ := h.adaptive
  exact ⟨i,fun N hn ↦ le_trans (Nat.le_add_left _ _) (hi N hn)⟩

theorem coeff : Linear coeffBits := by
  refine ⟨132,fun N hn ↦ ?_⟩
  have hp := precisionPos N
  have ht := coeffLinear (show 2 ≤ N by omega)
  omega

theorem power (h : Linear a) : LogWidth (fun N ↦ 2^a N) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,fun N hn ↦ Nat.pow_le_pow_right (by decide) (hi N hn)⟩

theorem unit (h : Linear a) : Record (unitAt a) := by
  obtain ⟨i,hi⟩ := h.power
  refine ⟨fun N ↦ 2^(i*precision N),⟨i,fun _ _ ↦ le_rfl⟩,?_⟩
  intro N hn
  change Enclosed _ [(2:ℤ)^a N]
  apply Enclosed.single _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
  rw [Int.natAbs_pow]
  exact hi N hn

end Linear

theorem identity : LogWidth id := by
  refine ⟨1,fun N _ ↦ ?_⟩
  rw [Nat.one_mul]
  exact le_trans (Nat.le_add_right _ 2) (Nat.le_pow_clog (by decide : 1 < 2) (N+2))

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
