import FastPrepSumBounds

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

theorem column (h : BatchData W z k' u') (flip : Bool) (j : Fin (numFields Build.Q Build.D)) :
    Writer W (fun x ↦ Codec.vecList.pack (row (termFor (W.N x) (z x) (k' x) j)
      (source (z x) (u' x) flip)))
      (fun x ↦ 5*((source (z x) (u' x) flip).length+1)+1) := by
  refine write (stream (h.source flip).length (single h flip j) ?_)
  intro β U q i v hi ht
  have hp := ((h.source flip).data v hi ht).1
  have hr := ((h.params.extend v).increment hp j)
  have hn : U.N = fun y ↦ W.N (q y) := funext v.size
  rw [hn] at hr
  exact hr

def tableTime (fields l : ℕ) := fields*(5*(l+1)+1)+2

theorem table (h : BatchData W z k' u') (flip : Bool) :
    Writer W (fun x ↦ payload (W.N x) (z x) (k' x) (u' x) flip)
      (fun x ↦ tableTime (numFields Build.Q Build.D) (source (z x) (u' x) flip).length) :=
  Writer.finite (e := Codec.vecList) (f' := fun x j ↦
    row (termFor (W.N x) (z x) (k' x) j) (source (z x) (u' x) flip)) (column h flip)

end Sums
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
