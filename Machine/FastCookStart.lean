import FastCookSizes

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

theorem bitCost (hn : Num (env W) n) : Scale.Sized W (steps n) :=
  sizedLog (hn.add (Num.const 1))

theorem bitShift (hn : Num (env W) n) : Shift (env W) (steps n) :=
  shiftUnit (clog (hn.add (Num.const 1))) (bitCost hn)

theorem initialShift (hb : Shift (env W) B) (hn : Num (env W) n) :
    Shift (env W) (fun x ↦ B x+8*Ladder.bits (n x)) :=
  hb.add (shiftUnit ((Num.const 8).mul (unitLog (bitShift hn))) (scaleMul (bitCost hn) 8))

theorem start (hb : Shift (env W) B) (hn : Num (env W) n) (hf : Generator W f) (j : Fin 9) :
    Z (env W) (fun x ↦ row B f n x 0 j) := by
  have hh := initialShift hb hn
  have hz : V (env W) (fun x ↦ (f x).eval (high (B x) (n x))) :=
    hf.eval _ (hh.add (Shift.const 2))
  have hi : V (env W) (fun x ↦ digitAt (B x) (f x) (n x) 0) := by
    simp only [first]
    exact ⟨hh.val,Z.const 0⟩
  fin_cases j
  · exact (unitLog (bitShift hn)).val
  · exact hn.val
  · exact (bitShift hn).val
  · exact hh.val
  · exact Z.const 64
  · exact hz.re
  · exact hz.im
  · exact hi.re
  · exact hi.im

end Power
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
