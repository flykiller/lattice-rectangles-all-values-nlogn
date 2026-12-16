import FastLedgerAxesExact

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
namespace Axes
open Line.ZTransform
variable {d' e' r l b H A u v z : ℕ} {dir : Bool}

structure Task where
  shape : Shape
  bits : ℕ
  amp : ℕ
  input : ℕ → VecZ

namespace Task

def route (B : Task) := B.shape.dims.reverse
def span (B : Task) := B.shape.size
def steps (B : Task) := B.route.length
def start (B : Task) : Layer := ⟨1,B.amp,B.input⟩
def layer (B : Task) (dir : Bool) (j : ℕ) := play dir B.bits B.start (B.route.take j)
def output (B : Task) (dir : Bool) := Array.ofFn fun i : Fin B.span ↦ (B.layer dir B.steps).vec i.val

theorem initial (B : Task) (dir : Bool) : B.layer dir 0 = B.start := rfl
theorem terminal (B : Task) (dir : Bool) : B.layer dir B.steps = run dir B.bits B.start B.shape := by
  rw [layer,steps,List.take_length];rfl

theorem here (B : Task) (dir : Bool) (hj : j < B.steps) :
    B.layer dir (j+1) = Layer.step dir B.bits (B.layer dir j) B.route[j] := by
  rw [layer,List.take_succ_eq_append_getElem (show j < B.route.length from hj),play,List.foldl_append]
  rfl

theorem exact (B : Task) (dir : Bool) (i : Ix B.shape) :
    (B.layer dir B.steps).vec i.val = Tensor.pass dir B.bits B.shape B.amp
      (fun j ↦ B.input j.val) i := by
  have he := exactPass (R:=B.start) B.shape dir B.bits (l:=0) (by exact Nat.zero_lt_one) 0 i
  rw [terminal]
  simpa only [point,start,mul_zero,Nat.add_zero,one_mul,zero_add] using he

theorem sweep (B : Task) (dir : Bool) :
    B.output dir = Array.ofFn fun i : Ix B.shape ↦
      (Tensor.sweep dir B.bits B.shape B.amp (fun j ↦ B.input j.val)).get i := by
  unfold output span
  congr 1
  funext i
  rw [sweepEq,B.exact]

end Task
end Axes
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
