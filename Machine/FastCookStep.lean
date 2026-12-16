import FastCookNext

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
namespace Cook
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
open Panel Panel.Ladder Line.ZTransform
namespace Power
variable {b h r : ℕ} {u : Digits.Code} {z : ℂ}
variable {f : α → Digits.Code} {B : α → ℕ}

theorem next (B : α → ℕ) (f : α → Digits.Code) (n : α → ℕ) (j : Fin 9) :
    Z (line (steps n) (row B f n)) (fun y ↦ row B f n y.1 (y.2.val+1) j) := by
  let E := line (steps n) (row B f n)
  have read := fun j ↦ Z.input (E := E) j
  have hr : Num E (fun y ↦ Ladder.bits (n y.1)-y.2.val) := read 0
  have hd : Z E (fun y ↦ 2^(Ladder.bits (n y.1)-y.2.val)) := read 2
  have hD : Z E (fun y ↦ 2^level (B y.1) (n y.1) y.2.val) := read 3
  have hc : Z E (fun y ↦ 2^(8*y.2.val+6)) := read 4
  have ht := nextDigit B f n
  fin_cases j
  · have hh : Num E (fun y ↦ Ladder.bits (n y.1)-(y.2.val+1)) :=
      (hr.sub (Num.const 1)).eq (fun _ => Nat.sub_sub _ _ _)
    exact hh.val
  · exact read 1
  · apply (hd.div (Z.const 2)).eq
    intro y
    change _ = (2:ℤ)^(Ladder.bits (n y.1)-(y.2.val+1))
    have hi : y.2.val < Ladder.bits (n y.1) := y.2.isLt
    rw [show Ladder.bits (n y.1)-y.2.val = Ladder.bits (n y.1)-(y.2.val+1)+1 by omega,pow_succ]
    exact Int.mul_ediv_cancel _ (by decide)
  · apply (hD.div (Z.const 256)).eq
    intro y
    have hi : y.2.val < Ladder.bits (n y.1) := y.2.isLt
    rw [levelEq hi, pow_add _ _ 8]
    exact Int.mul_ediv_cancel _ (by decide : (256:ℤ) ≠ 0)
  · apply (hc.mul (Z.const 256)).eq
    intro y
    change _ = (2:ℤ)^(8*(y.2.val+1)+6)
    rw [show 8*(y.2.val+1)+6 = 8*y.2.val+6+8 by omega,pow_add _ _ 8]; rfl
  · exact read 5
  · exact read 6
  · exact ht.re
  · exact ht.im

end Power
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
