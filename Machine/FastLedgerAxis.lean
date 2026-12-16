import FastCookComplete
import FastBlueBudget
import FastCycleBudget
import ScanCost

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

variable {r l : ℕ} {u : Shape}

def axisLoad (n : ℕ) := if n ≤ 1 then 0 else Nat.clog 2 n+2

def height : Shape → ℕ
  | .one => 0
  | .axis n => axisLoad n
  | .both a b => height a + height b

def setup : Shape → ℕ
  | .one => 0
  | .axis n => if n ≤ 1 then 0 else n
  | .both a b => setup a + setup b

theorem logPair (hr : 0 < r) (hl : 0 < l) :
    Nat.log 2 r + Nat.log 2 l ≤ Nat.log 2 (r*l) := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.pow_log_le_self _ hr.ne') (Nat.pow_log_le_self _ hl.ne')

theorem singleHeight (n : ℕ) : axisLoad n ≤ 4*Nat.log 2 n := by
  unfold axisLoad
  split
  · omega
  · have hn : 1 < n := by omega
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) (Nat.pow_pred_clog_lt_self 2 hn).le
    rw [Nat.pred_eq_sub_one] at this
    have := Nat.log_pos (by decide : 1 < 2) hn
    omega

theorem depth (hu : 0 < u.size) : height u ≤ 4*Nat.log 2 u.size := by
  induction u with
  | one => exact Nat.zero_le _
  | axis n => exact singleHeight n
  | both a b ia ib =>
    change 0 < a.size*b.size at hu
    have ha := Nat.pos_of_mul_pos_right hu
    have hb := Nat.pos_of_mul_pos_left hu
    exact (Nat.add_le_add (ia ha) (ib hb)).trans
      ((Nat.mul_add _ _ _).symm.le.trans (Nat.mul_le_mul_left 4 (logPair ha hb)))

theorem shared (hu : 0 < u.size) :
    setup u ≤ u.size ∧ (u.size = 1 → setup u = 0) := by
  induction u with
  | one => exact ⟨by decide,fun _ => rfl⟩
  | axis n =>
    simp only [Shape.size,setup]
    split <;> omega
  | both a b ia ib =>
    change 0 < a.size*b.size at hu
    have ha := Nat.pos_of_mul_pos_right hu
    have hb := Nat.pos_of_mul_pos_left hu
    obtain ⟨hl,hu'⟩ := ia ha
    obtain ⟨hr,hv⟩ := ib hb
    simp only [Shape.size,setup]
    by_cases h : a.size = 1
    · rw [hu' h,h,one_mul];omega
    by_cases g : b.size = 1
    · rw [hv g,g,mul_one];omega
    have : a.size+b.size ≤ a.size*b.size := by
      have ht := Nat.mul_le_mul_left a.size (by omega : 2 ≤ b.size)
      have hr := Nat.mul_le_mul_right b.size (by omega : 2 ≤ a.size)
      omega
    omega
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
