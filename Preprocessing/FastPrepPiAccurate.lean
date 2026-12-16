import FastPrepPi
import FastSeriesPhase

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


open Line.ZTransform

theorem roundedPi (h : Num (env W) n) (hs : Scale.Sized W n) :
    let v := fun x ↦ Series.piCode.eval (n x)
    Computes W (fun x ↦ (v x).1) ∧ Computes W (fun x ↦ (v x).2) ∧
      ∀ x, ‖unpack (n x) (v x) - (Real.pi:ℂ)‖ ≤ stepSize (n x) := by
  have t := piAt h hs
  exact ⟨realize t.re,realize t.im,fun x ↦ Series.piGood.accurate _⟩

end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
