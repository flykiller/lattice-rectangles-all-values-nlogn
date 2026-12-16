import FastPrepSumComplete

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

theorem rankLength (pick : VecZ → Bool) (xs : List VecZ) (ys : List ℤ) :
    (World.join (Ranks.rankCodec.pack (Ranks.counts pick xs))
      (World.join (Codec.vecList.pack (Ranks.kept pick xs)) ys)).length ≤
        Ranks.cost xs.length ys.length := by
  change (World.join (Codec.unsigned.arrayWords (Ranks.counts pick xs))
    (World.join (Codec.vec.arrayWords (Ranks.kept pick xs)) ys)).length ≤ _
  simp only [World.join,List.length_cons,List.length_append,FixedWidth.unsigned.length,
    FixedWidth.vec.length,Ranks.size,Ranks.cost]
  have := Ranks.shorter pick xs
  omega

theorem length (N : ℕ) (s : Build.Shape) (key : Key) (u : VecZ) (flip : Bool) :
    (Codec.block.pack (record N s key u flip)).length ≤
      Ranks.cost (source s u flip).length
        (tableTime (numFields Build.Q Build.D) (source s u flip).length) := by
  rw [packed]
  apply le_trans (rankLength ..)
  have := tableLength N s key u flip
  unfold Ranks.cost
  omega

theorem rate (hk : k ≤ L) (hp : 0 < L) (fields : ℕ) :
    Ranks.cost k (tableTime fields k) ≤ (19+11*fields)*L := by
  have hh : 5*(k+1)+1 ≤ 11*L := by omega
  have hm := Nat.mul_le_mul_left fields hh
  rw [← Nat.mul_assoc,Nat.mul_comm fields 11] at hm
  rw [Ranks.cost,tableTime,Nat.add_mul]
  omega

end Sums
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
