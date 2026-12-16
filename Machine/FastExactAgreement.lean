import FastExactMemory

namespace Rectangles.Analysis.Digits.Fast.Exact
open Line Line.Fixed Safe Finset Far Line.ZTransform
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

open RegularCount CyclicRow.Ram.Flow.Cells CyclicRow.Ram.Flow.Cells.Setup
open CyclicRow.Ram.Flow.Cells.World CyclicRow.Ram.Flow.Cells.Setup.SeriesWork

variable {a : ℕ}

structure Budget (p w : ℕ) : Prop where
  group : 316*p+1354 ≤ w
  row : 35*p+473 ≤ w
  bucket : 113*p+1642 ≤ w
  term : 13*p ≤ w
  main : 30*p+380 ≤ w
  inverse : 54*p+606 ≤ w
  product : 2*(54*p+606)+4 ≤ w

theorem budget (hn : 2^32 ≤ N) (ha : 2048 ≤ a) : Budget (precision N) (a*precision N) := by
  have := Signal.digitsLarge hn
  have := Nat.mul_le_mul_right (precision N) ha
  constructor <;> omega

theorem positionFits (hn : 2^32 ≤ N) (ha : 2048 ≤ a) :
    64*N^2 < 2^(a*precision N) := by
  have hp := Signal.digitsLarge hn
  have h := Nat.mul_le_mul_right (precision N) ha
  calc
    _ ≤ 64*(2^precision N)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Signal.powerSize _) _)
    _ = 2^(6+precision N*2) := by rw [pow_add,pow_mul]; rfl
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem indexFits (hn : 2^32 ≤ N) (ha : 2048 ≤ a) :
    grid N ≤ 2^(a*precision N) ∧ MainFFT.len N ≤ 2^(a*precision N) ∧
    ∀ i, MainFFT.address N i < 2^(a*precision N) := by
  have hp := Signal.digitsLarge hn
  have h := Nat.mul_le_mul_right (precision N) ha
  have h1 := (MainFFT.widthBound N).1
  have hl : MainFFT.len N ≤ 2^(a*precision N) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : MainFFT.stages N ≤ a*precision N)
  have he := (gridBounds N (by omega)).2.1
  have ht := positionFits hn ha
  have hu : N ≤ N^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨by omega,hl,fun i => (address _ _).trans_le hl⟩

end Rectangles.Analysis.Digits.Fast.Exact
