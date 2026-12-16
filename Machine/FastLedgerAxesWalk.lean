import FastLedgerAxes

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

/-- Pitch counts consecutive coordinates between neighbours along the
    current axis. All axes keep the same fixed-point precision. -/
structure Layer where
  pitch : ℕ
  amp : ℕ
  vec : ℕ → VecZ

def Layer.line (R : Layer) (n r : ℕ) (i : Fin n) := R.vec (atRow R.pitch n r i.val)

def Layer.step (dir : Bool) (H : ℕ) (R : Layer) (n : ℕ) : Layer :=
  ⟨R.pitch*n,grow (.axis n) R.amp,fun k ↦
    if h : 0 < n then axisPass n dir H R.amp (R.line n (track R.pitch n k))
      ⟨place R.pitch n k,Nat.mod_lt _ h⟩ else 0⟩

def play (dir : Bool) (H : ℕ) (R : Layer) (ns : List ℕ) := ns.foldl (Layer.step dir H) R

def run (dir : Bool) (H : ℕ) (R : Layer) (s : Shape) := play dir H R s.dims.reverse

variable {R : Layer} {a' b' : Shape}

theorem one (dir : Bool) (H : ℕ) (R : Layer) : run dir H R .one = R := rfl
theorem axis (dir : Bool) (H : ℕ) (R : Layer) (m : ℕ) :
    run dir H R (.axis m) = Layer.step dir H R m := rfl

theorem both (dir : Bool) (H : ℕ) (R : Layer) (a b : Shape) :
    run dir H R (.both a b) = run dir H (run dir H R b) a := by
  simp only [run,Shape.dims,List.reverse_append,play,List.foldl_append]

theorem controls (dir : Bool) (H : ℕ) (R : Layer) (s : Shape) :
    (run dir H R s).pitch = R.pitch*s.size ∧ (run dir H R s).amp = grow s R.amp := by
  induction s generalizing R with
  | one => simp [one,Shape.size,grow,delta]
  | axis n => exact ⟨rfl,rfl⟩
  | both a b ih ig =>
    rw [both,(ih _).1,(ih _).2,(ig _).1,(ig _).2,Shape.size,growBoth]
    exact ⟨by ring,rfl⟩

theorem along (hl : l < R.pitch) (dir : Bool) (H k : ℕ) (i : Fin m) :
    (Layer.step dir H R m).vec (point R.pitch m k l i.val) =
      axisPass m dir H R.amp (fun j ↦ R.vec (point R.pitch m k l j.val)) i := by
  have hp := Nat.zero_lt_of_lt i.isLt
  have he : R.line m (track R.pitch m (point R.pitch m k l i.val)) =
      (fun j : Fin m ↦ R.vec (point R.pitch m k l j.val)) := by
    funext j
    rw [Layer.line,select hl i.isLt]
  simp only [Layer.step,dite_eq_left hp,he]
  exact congrArg _ (Fin.ext (parts hl i.isLt k).2)

end Axes
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
