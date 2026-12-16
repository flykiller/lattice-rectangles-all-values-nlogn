import FastPrepMagnitude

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

theorem phaseProduct (hd : Num (env W) d) (hi : Num (env W) p) (hp : ∀ x, 0 < d x) :
    Generator W (fun x ↦ RootBank.splitPhase (d x) (p x)) :=
  (phase hd (split hd hi).1 hp).mul (phase hd (split hd hi).2 hp)

theorem rotation (hn : Num W.env W.N) (hr : Num W.env (fun x ↦ (W.N x).sqrt))
    (hi : Num W.env p) (ht : ∀ x, p x < (rotations (W.N x)).size) :
    V (env W) (fun x ↦ (rotations (W.N x)).getD (p x) 0) := by
  have he (x : α) : p x < Level.denominator (W.N x) := by simpa only [rotSize] using ht x
  have h := phaseProduct (number (Scale.denominator hn)) (number hi)
    (fun x ↦ Nat.zero_lt_of_lt (he x))
  apply (h.eval _ (unit hn hr)).eq
  intro x
  exact (RootBank.tableEq (RootBank.prec (W.N x)) (he x)).symm

end Points
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
