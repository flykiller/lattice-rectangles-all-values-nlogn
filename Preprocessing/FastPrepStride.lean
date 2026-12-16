import FastPrepRootLoop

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


namespace Points
variable {d : α → ℕ}
open Seeds (steps)

theorem stride (h : Num (env W) d) : Num (env W) (fun x ↦ RootBank.stride (d x)) :=
  (squareRoot h).add (Num.const 1)

theorem split (h : Num (env W) d) (hi : Num (env W) p) :
    Num (env W) (fun x ↦ p x % RootBank.stride (d x)) ∧
    Num (env W) (fun x ↦ p x / RootBank.stride (d x) * RootBank.stride (d x)) :=
  ⟨hi.mod (stride h),(hi.div (stride h)).mul (stride h)⟩

end Points
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
