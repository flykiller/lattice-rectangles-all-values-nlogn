import FastPrepSeedPrograms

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


namespace BinaryRoot
def depth (m : ℕ) := Nat.clog 2 (m+1)
def unit (m i : ℕ) := 2^(depth m-i)
def part (m i : ℕ) := m.sqrt / unit m i
def row (n : α → ℕ) (x : α) (i : ℕ) : Fin 4 → ℤ :=
  ![(↑(depth (n x)-i):ℤ),↑(n x),↑(unit (n x) i),↑(part (n x) i)]

theorem enough (m : ℕ) : m < 2^depth m :=
  Nat.le_pow_clog (by decide : 1 < 2) (m+1)

theorem half (hi : i < depth m) : unit m (i+1) = unit m i / 2 := by
  unfold unit
  rw [show depth m-i = depth m-(i+1)+1 by omega,pow_succ,Nat.mul_div_cancel _ (by decide)]

theorem next (hi : i < depth m) :
    let a := 2*part m i
    let b := (a+1)*unit m (i+1)
    part m (i+1) = if m < b*b then a else a+1 := by
  dsimp only
  have he : part m i = part m (i+1) / 2 := by
    unfold part unit
    rw [Nat.div_div_eq_div_mul,show depth m-i = depth m-(i+1)+1 by omega,pow_succ]
  have hp : 0 < unit m (i+1) := by unfold unit; positivity
  have hf := (Nat.le_div_iff_mul_le (x := 2*part m i+1) (y := m.sqrt) hp).trans Nat.le_sqrt
  change 2*part m i+1 ≤ part m (i+1) ↔ _ at hf
  split <;> omega
end BinaryRoot
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
