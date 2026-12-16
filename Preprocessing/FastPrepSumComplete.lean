import FastPrepSumColumn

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

theorem emit (h : BatchData W z k' u') (flip : Bool) :
    Emits W (fun x ↦ Codec.block.pack (record (W.N x) (z x) (k' x) (u' x) flip))
      (fun x ↦ let l := (source (z x) (u' x) flip).length
        Ranks.cost l (tableTime (numFields Build.Q Build.D) l)) := by
  apply ((h.source flip).emit (table h flip).emit).eq
  intro x
  exact (packed ..).symm

theorem colLength (f' : VecZ → VecZ) (xs : List VecZ) :
    (Codec.vecList.pack (row f' xs)).length ≤ 5*(xs.length+1) := by
  change (Codec.vec.arrayWords _).length ≤ _
  rw [FixedWidth.vec.length,size]
  omega

theorem tableLength (N : ℕ) (s : Build.Shape) (key : Key) (u : VecZ) (flip : Bool) :
    (payload N s key u flip).length ≤
      tableTime (numFields Build.Q Build.D) (source s u flip).length := by
  apply le_trans (tabSize (e := Codec.vecList) (f := fun j ↦
    row (termFor N s key j) (source s u flip)) (fun _ ↦ colLength ..))
  unfold tableTime arrLen
  rw [Nat.mul_add (numFields Build.Q Build.D) _ 1,Nat.mul_one]
  omega

end Sums
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
