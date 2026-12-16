import FastLedgerComplete
import FastSignalSweep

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
namespace Canopy
open Ledger Ledger.Strand Safe
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}

/-- An interval has at most this many samples for a fixed turn and frequency. -/
def width (N j : ℕ) := 2 * Sweep.radius N / j + 1
def stride (N : ℕ) := 4 * Sweep.radius N + 4 * N.sqrt + 1
def slots (N : ℕ) := (2*N.sqrt-1) * stride N

theorem stridePos (N : ℕ) : 0 < stride N := Nat.succ_pos _
theorem widthPos (N j : ℕ) : 0 < width N j := Nat.succ_pos _

theorem spanBound (hj : 1 ≤ j) (hl : j < 2*N.sqrt) : (j+1)*width N j ≤ stride N := by
  calc
    _ ≤ 2*j*width N j := Nat.mul_le_mul_right _ (by omega)
    _ = 2*((2*Sweep.radius N/j)*j) + 2*j := by unfold width; ring
    _ ≤ _ := by unfold stride; have := Nat.div_mul_le_self (2*Sweep.radius N) j; omega

theorem arcBound {u r : ℕ} (hj : 0 < j) (hs : u ≤ Sweep.lastAt N (j,r)) :
    u - Sweep.firstAt N (j,r) < width N j := by
  have ha : Sweep.lower N (j,r) ≤ Sweep.firstAt N (j,r)*j := by
    have := (Nat.div_lt_iff_lt_mul hj).mp
      (show (Sweep.lower N (j,r) + j - 1) / j < Sweep.firstAt N (j,r)+1 from Nat.lt_succ_self _)
    rw [Nat.succ_mul] at this
    omega
  rw [Sweep.lastAt,Nat.le_div_iff_mul_le hj] at hs
  unfold Sweep.lower at ha
  dsimp only at hs ha
  rw [width,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hj,Nat.sub_mul]
  omega

theorem radiusBound (hn : 2 ≤ N) : N.sqrt * Sweep.radius N ≤ 8192 * (N * precision N) := by
  have hw : widthNum N ≤ 65536 * precision N := by
    have := precisionPos N
    unfold widthNum spanP
    split <;> omega
  have hr : 32 * N.sqrt * Sweep.radius N ≤ widthNum N * grid N := Nat.mul_div_le _ _
  have hx := hr.trans (Nat.mul_le_mul hw (gridBounds N hn).2.1)
  rw [show 65536 * precision N * (4*N) = 32 * (8192 * (N * precision N)) by ring,
    Nat.mul_assoc] at hx
  omega

theorem slotsBound (hn : 2 ≤ N) : slots N ≤ 65546 * (N * precision N) := by
  calc
    _ ≤ (2*N.sqrt) * stride N := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = 8*(N.sqrt*Sweep.radius N) + 8*(N.sqrt*N.sqrt) + 2*N.sqrt := by unfold stride; ring
    _ ≤ _ := by
      have := radiusBound hn
      have := Nat.sqrt_le N
      have := Nat.sqrt_le_self N
      have := Nat.le_mul_of_pos_right N (precisionPos N)
      omega

end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
