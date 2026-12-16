import FastPrepSumRate

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 128000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Pages
open Line.Build Cells.Setup.Frame
variable {δ : Type} {e : Codec γ} {y₀ : γ} {a' b' i' j' : α → ℕ}
variable {z : α → Build.Shape} {k' : α → Key} {u' : α → VecZ}
variable {b K L H M' : ℕ}

variable {s : Build.Shape} {u : VecZ} {flip : Bool}
attribute [local irreducible] Words.boxBits Words.boxSigned Catalogue.weights
  Direction.store Direction.table

attribute [local irreducible] Catalogue.marked Catalogue.arrange
namespace Sums

variable {key : Key}

noncomputable def factor := 19+11*numFields Build.Q Build.D
noncomputable def budget (N : ℕ) := factor*limit N

theorem atGrid (h : admitted N s) (u : VecZ) (flip : Bool) :
    Ranks.cost (source s u flip).length
      (tableTime (numFields Build.Q Build.D) (source s u flip).length) ≤ budget N := by
  rw [source,orderedLen]
  exact rate h (lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) h) _

theorem space (h : admitted N s) (key : Key) (u : VecZ) (flip : Bool) :
    (Codec.block.pack (record N s key u flip)).length ≤ budget N :=
  (length ..).trans (atGrid h u flip)

theorem writeBlock (h : BatchData W z k' u') (flip : Bool) :
    Emits W (fun x ↦ Codec.block.pack (record (W.N x) (z x) (k' x) (u' x) flip))
      (fun x ↦ budget (W.N x)) :=
  (emit h flip).bound (fun x _ ↦ atGrid (h.params.grid.allowed x) _ _)

end Sums
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
