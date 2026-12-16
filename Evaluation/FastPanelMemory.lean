import FastPanelExtent

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

open CyclicRow.Ram.Flow.Cells CyclicRow.Ram.Flow.Cells.Calc CyclicRow.Ram.Flow.Cells.Setup
open CyclicRow.Ram.Flow.Cells.World
variable {α β : Type} {W : World α} {U : World β} {q : β → α}
variable {u v : α → Digits.Code} {f : α → VecZ} {m n h p t r' y : α → ℕ}
variable {g B H : ℕ} {a : α → Cache}

open CyclicRow.Ram.Flow.Cells.Setup.Frame (arrLen)

theorem planeLE (hi : 0 < i) (hj : 0 < j) (d : ℕ) :
    planeSize i j d ≤ (arrLen d 5 + 3)*(i*j)+1 := by
  have he := Nat.le_mul_of_pos_right i hj
  have hp := Nat.mul_pos hi hj
  unfold planeSize arrLen
  nlinarith only [he,hp]

def memoryFactor (g : ℕ) := 28 + (arrLen (shorter g) 5 + 3)*siteFactor 0

theorem memory (hn : 2 ≤ N) (g : ℕ) : space N g ≤ memoryFactor g*(N+1) := by
  have hh : bankSizeWords N + 2 ≤ 28*(N+1) := by
    have := (gridBounds N hn).2.1
    unfold bankSizeWords arrLen
    omega
  have hf := fineBound N 0
  rw [pow_zero,mul_one] at hf
  have ht := Nat.mul_le_mul_left (arrLen (shorter g) 5 + 3) hf
  have hp := planeLE (sidePos N (fine N)) (colsPos N (fine N)) (shorter g)
  unfold sites at ht
  unfold memoryFactor space
  rw [Nat.add_mul,Nat.mul_assoc _ (siteFactor 0)]
  omega

theorem tableSize (hn : 2 ≤ N) (g H : ℕ) :
    (layout.pack (prepare N g H)).length ≤ memoryFactor g*(N+1) :=
  (length N g H).trans_le (memory hn g)

end Rectangles.Analysis.Digits.Fast.Panel
