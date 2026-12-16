import FastPrepPointArrays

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

theorem nrot (hn : 2^32 ≤ N) : Level.denominator N ≤ 4*N :=
  (gridBounds N (by omega)).2.1

theorem length (N : ℕ) :
    (Codec.points.pack (Radial.points N)).length = 3*(N.sqrt+1+Level.denominator N)+3 := by
  change (World.join (Codec.vec.arrayWords (magnitudes N)) (Codec.vec.arrayWords (rotations N))).length = _
  rw [World.join,List.length_cons,List.length_append,Frame.FixedWidth.vec.length,
    Frame.FixedWidth.vec.length,magSize,rotSize]
  omega

theorem space (hn : 2^32 ≤ N) :
    (Codec.points.pack (Radial.points N)).length ≤ 15*N+6 := by
  rw [length]
  have := nrot hn
  have := Nat.sqrt_le_self N
  omega

theorem time (hn : 2^32 ≤ N) : charge N ≤ 20*(N+1)*precision N := by
  rw [charge,magSize,rotSize]
  have h := precisionPos N
  have a : precision N+3 ≤ 4*precision N := by omega
  have b : N.sqrt+1+Level.denominator N ≤ 5*N+1 := by
    have := nrot hn
    have := Nat.sqrt_le_self N
    omega
  have t := Nat.mul_le_mul a b
  rw [Nat.mul_add] at t
  nlinarith only [t,h]
end Points
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
