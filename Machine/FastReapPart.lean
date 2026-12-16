import FastReapWeights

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
namespace Reap
open Ledger Ledger.Strand Safe
open Finset Rectangles.Sieve Rectangles.FastSieve Brush
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Prefix
variable {I J : α → ℕ}

inductive Slot where
  | x0 | x1 | x2 | y0 | y1

def part (s : Rectangles.Moments) : Slot → ℤ
  | .x0 => s.x0
  | .x1 => s.x1
  | .x2 => s.x2
  | .y0 => s.y0
  | .y1 => s.y1

def newValue (n x y : ℤ) : Slot → ℤ
  | .x0 => x
  | .x1 => n*x
  | .x2 => n*n*x
  | .y0 => y
  | .y1 => n*y

def value (b : Slot) (N i : ℕ) := part (data N i) b

theorem initial (b : Slot) (N : ℕ) : value b N 0 = 0 := by cases b <;> rfl
theorem advance (b : Slot) (N i : ℕ) : value b N (i+1) =
    value b N i + newValue (↑(i+1:ℕ)) (xVal N (i+1)) (yVal N (i+1)) b := by
  cases b <;> rfl

theorem cap (hi : i ≤ N) (hn : 2^32 ≤ N) {z : ℤ} {c : ℤ} (hc : 0 ≤ c) (hu : c ≤ 6)
    (hk : k ≤ 7) (hs : Rectangles.FastSieve.span ((i:ℤ)*(c*(N:ℤ)^k)) z) :
    |z| ≤ (2:ℤ)^(11*precision N) := by
  have hh : (1:ℤ) ≤ N := by omega
  have hp : (N:ℤ) ≤ 2^precision N := by exact_mod_cast precisionBound N
  rw [abs_of_nonneg hs.1]
  calc
    _ ≤ _ := hs.2
    _ ≤ (N:ℤ)*(6*(N:ℤ)^7) :=
      mul_le_mul (by exact_mod_cast hi)
        (mul_le_mul hu (pow_le_pow_right₀ hh hk) (by positivity) (by decide)) (by positivity) (by positivity)
    _ = 6*(N:ℤ)^8 := by ring
    _ ≤ 2^3*(2^precision N:ℤ)^8 :=
      mul_le_mul (by decide) (pow_le_pow_left₀ (by positivity) hp _) (by positivity) (by decide)
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      exact pow_le_pow_right₀ (by decide) (by have := precisionPos N;omega)

theorem bits (b : Slot) (hn : 2^32 ≤ N) (hi : i ≤ N) :
    |value b N i| ≤ (2:ℤ)^(11*precision N) := by
  obtain ⟨a,c,d,e,f⟩ := small hn hi
  cases b
  · exact cap hi hn (by decide) (by decide) (by decide) a
  · exact cap hi hn (by decide) (by decide) (by decide) c
  · exact cap hi hn (by decide) (by decide) (by decide) d
  · exact cap hi hn (by decide) (by decide) (by decide) e
  · exact cap hi hn (by decide) (by decide) (by decide) f

end Prefix
end Reap
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
