import FastAdaptiveLayout
import FastExtraBound
import FastTableInputs

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line
open Tensor (Cap)

/-- A single word-size multiplier for the whole family of inputs. -/
def LogWidth (f : ℕ → ℕ) : Prop :=
  ∃ k : ℕ, ∀ N : ℕ, 2^32 ≤ N → Cap (f N) (k * precision N)

namespace LogWidth
variable {f g : ℕ → ℕ}

theorem fixed (b : ℕ) : LogWidth (fun _ ↦ b) := by
  refine ⟨Nat.clog 2 b, fun N _ ↦ ?_⟩
  exact (show Cap b (Nat.clog 2 b) from Nat.le_pow_clog (by decide) b).enlarge
    (Nat.le_mul_of_pos_right _ (precisionPos N))

theorem ofBound (hf : LogWidth f) (h : ∀ N, 2^32 ≤ N → g N ≤ f N) : LogWidth g := by
  obtain ⟨k,hk⟩ := hf
  exact ⟨k, fun N hn ↦ le_trans (h N hn) (hk N hn)⟩

theorem add (hf : LogWidth f) (hg : LogWidth g) : LogWidth (fun N ↦ f N + g N) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨max a b + 1, fun N hn ↦ ((ha N hn).plus (hb N hn)).enlarge ?_⟩
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add (max_le (Nat.mul_le_mul_right _ (le_max_left _ _))
    (Nat.mul_le_mul_right _ (le_max_right _ _))) (precisionPos N)

theorem mul (hf : LogWidth f) (hg : LogWidth g) : LogWidth (fun N ↦ f N * g N) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b, fun N hn ↦ ?_⟩
  rw [Nat.add_mul]
  exact (ha N hn).times (hb N hn)

theorem pow (hf : LogWidth f) (j : ℕ) : LogWidth (fun N ↦ f N ^ j) := by
  induction j with
  | zero => simpa only [pow_zero] using fixed 1
  | succ j ih => simpa only [pow_succ] using ih.mul hf

theorem total {u : ℕ → ℕ → ℕ} (j : ℕ) (h : ∀ i < j, LogWidth (fun N ↦ u N i)) :
    LogWidth (fun N ↦ Regular.total (u N) j) := by
  induction j with
  | zero => exact fixed 0
  | succ j ih =>
    exact (ih (fun i hi ↦ h i (by omega))).add (h j (by omega))

theorem bitCount : LogWidth precision :=
  ⟨1, fun N _ ↦ by rw [Nat.one_mul]; exact Nat.lt_two_pow_self.le⟩

theorem adaptive (h : LogWidth f) :
    ∃ k : ℕ, ∀ N, 2^32 ≤ N → coeffBits N + 7 + extra (f N) ≤ k * precision N := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a+142, fun N hn ↦ ?_⟩
  have hp := precisionPos N
  have hc := coeffLinear (show 2 ≤ N by omega)
  have he := (ha N hn).extraBound
  rw [Nat.add_mul]
  omega

end LogWidth
end Rectangles.Analysis.Digits.Fast.RegularCount
