import FastReapPrefix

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

def five := (tape .x0).both ((tape .x1).both ((tape .x2).both ((tape .y0).both (tape .y1))))
noncomputable def solved := Pass.solved.both five

theorem measureFive : Measured five :=
  Tapes.measuredBoth (Tapes.measuredBoth (Tapes.measuredBoth
    (Tapes.measuredBoth (measure .y1) (tape .y0)) (tape .x2)) (tape .x1)) (tape .x0)

theorem spaceFive : Tapes.LinearSpace five :=
  (space .x0).both ((space .x1).both ((space .x2).both ((space .y0).both (space .y1))))

theorem total (h : Cook.Inputs W) (u : Tapes.Present W Pass.solved) : Issued.Total W five :=
  Issued.Total.both (issue h u .x0) (measure .x0)
    (Issued.Total.both (issue h u .x1) (measure .x1)
      (Issued.Total.both (issue h u .x2) (measure .x2)
        (Issued.Total.both (issue h u .y0) (measure .y0) (issue h u .y1))))

theorem assembled : Arena.Recipe solved :=
  Issued.chain Pass.assembled measureFive spaceFive (fun h a ↦ total h a)

theorem present (u : Tapes.Present W solved) (b : Slot) : Tapes.Present W (tape b) := by
  have ha := u.split.2
  obtain ⟨x₀,z⟩ := Tapes.Present.split ha
  obtain ⟨x₁,z⟩ := Tapes.Present.split z
  obtain ⟨x₂,z⟩ := Tapes.Present.split z
  obtain ⟨y₀,y₁⟩ := Tapes.Present.split z
  cases b
  · exact x₀
  · exact x₁
  · exact x₂
  · exact y₀
  · exact y₁

theorem read (u : Tapes.Present W solved) (hi : Num W.env I)
    (hu : ∀ x, I x ≤ W.N x) (b : Slot) :
    Z W.env (fun x ↦ value b (W.N x) (I x)) :=
  Bins.load (p:=fun x ↦ W.N x+1) (f:=fun x ↦ value b (W.N x))
    (present u b) hi (fun x ↦ Nat.lt_succ_of_le (hu x))

end Prefix
end Reap
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
