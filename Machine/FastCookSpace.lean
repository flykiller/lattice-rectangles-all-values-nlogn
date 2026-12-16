import FastCookBounds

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
open Safe WindowDigits
namespace Weights
variable {b : ℕ → ℕ} {B I J : α → ℕ} {H : ℕ}

theorem lineLength (N H m : ℕ) :
    (lineCode.pack (lineAt N H m)).length = arrLen N.sqrt 5 := by
  rw [show lineCode.pack (lineAt N H m) = cells.arrayWords (lineAt N H m) from rfl,
    fixed.length,lineSize];rfl

theorem length (N H : ℕ) :
    (matrix.pack (work N H)).length = arrLen N.sqrt (arrLen N.sqrt 5) :=
  tabLength (e:=lineCode) (f:=lineAt N H) _ (lineLength N H)

theorem space (hn : 2^32 ≤ N) (H : ℕ) : (matrix.pack (work N H)).length ≤ 9*N := by
  rw [length,arrLen,arrLen]
  have h := Nat.sqrt_le N
  have hh := Nat.sqrt_le_self N
  rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc,Nat.mul_one]
  omega

theorem rowsBound (hn : 2 ≤ N) (H : ℕ) : Enclosed
    (Enclosed.cost N (Enclosed.cost N (cellWords H))) (matrix.pack (work N H)) := by
  apply Enclosed.tab (d:=lineCode) (f:=fun i : Fin N.sqrt ↦ lineAt N H i.val) _ (Nat.sqrt_le_self _)
  intro i
  exact Enclosed.tab (d:=cells) (f:=fun j : Fin N.sqrt ↦ cell N H i.val j.val)
    (fun j => cellBound hn j.isLt _ _) (Nat.sqrt_le_self _)

theorem tableBound (h : BSize.Linear b) : Tapes.Bound (whole b) := by
  have hl := (scaleLinear h).power.add (LogWidth.fixed 2)
  have hc : LogWidth (fun N ↦ cellWords (scaleAt b N)) := (hl.add hl).add (LogWidth.fixed 1)
  have m : Measured lineCode := Measured.array fixed.measured (0,0)
  apply Tapes.Bound.ofFamily (k:=9) (m.array #[])
  · exact ⟨_,BSize.cost BSize.identity (BSize.cost BSize.identity hc),
      fun N hn => rowsBound (N:=N) (by omega) _⟩
  · exact fun _ hn => space hn _

end Weights
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
