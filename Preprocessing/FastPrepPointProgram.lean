import FastPrepPointSupply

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

theorem pointProgram (h : X.HasRoot) (hp : ∀ x, X.Sound x → divisionSpace (X.N x) ≤ n x)
    (l : X.Located n (fun x ↦ 3*((X.N x).sqrt+1+Level.denominator (X.N x))+3)) :
    X.Supplies n Codec.points (fun x ↦ Radial.points (X.N x))
      (fun x ↦ 20*(X.N x+1)*precision (X.N x)) ∧
    ∀ x, X.Sound x → (Codec.points.pack (Radial.points (X.N x))).length ≤ 15*X.N x+6 := by
  refine ⟨supply h hp ⟨l.low,?_,l.start⟩,fun x hx ↦ space hx.large⟩
  intro x hx
  rw [length]
  exact l.high x hx

end Points
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
