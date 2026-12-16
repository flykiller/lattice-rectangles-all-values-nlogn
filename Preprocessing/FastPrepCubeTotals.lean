import FastPrepCubeVolume

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 158000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Cubes
open Nodal (orders)
variable {l : ℕ} {a' i' j' k' : α → ℕ} {w' : Bool}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ WidthProof.factor
  Words.rowSigned

open Cells.Setup.Frame (arrLen arrTime)
noncomputable section

attribute [local irreducible] CyclicRow.build queryRows CyclicRow.touches
variable {b d f K : ℕ}

def widthFactor := (vectorLength+8)*budget

theorem cubeLength (hn : 2^32 ≤ N) : totalLen N ≤ widthFactor*(N+1) := by
  apply (volumeSize N).trans
  rw [widthFactor,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ((volumeBound hn).trans (Nat.mul_le_mul_left _ (Nat.le_succ N)))

theorem cubeRate {a b d t : ℕ} (ht : 0 < t) (h : a ≤ b*d) :
    (t+17)*a ≤ 18*b*d*t := by
  apply (Nat.mul_le_mul (show t+17 ≤ 18*t by omega) h).trans
  exact le_of_eq (by ring)

theorem cubeTime (hn : 2^32 ≤ N) : totalTime N ≤ 18*budget*(N+1)*precision N := by
  have hv := (volumeBound hn).trans (Nat.mul_le_mul_left budget (Nat.le_add_right N 1))
  exact (volumeTime N).trans (cubeRate (precisionPos N) hv)


def rowLen (N : ℕ) := 4*totalLen N+(CenterValues.lower N).length+4
def rowCost (N : ℕ) := 4*totalTime N+CenterValues.lowerTime N+4

theorem rowSize (N : ℕ) :
    (Codec.rowTables.pack (queryRows N)).length = rowLen N := by
  change (World.join
    (World.join (Codec.series.pack (queryRows N).first) (Codec.series.pack (queryRows N).second))
    (CenterValues.lower N)).length = _
  have hx : (queryRows N).first = CyclicRow.build N 1 := by
    simp only [queryRows,InterpWidth.tables]
  have hy : (queryRows N).second = CyclicRow.build N 2 := by
    simp only [queryRows,InterpWidth.tables]
  rw [hx,hy,World.join,World.join,List.length_cons,List.length_append,
    List.length_cons,List.length_append,seriesSize N (Or.inl rfl),seriesSize N (Or.inr rfl),rowLen]
  omega

theorem aggregate {t x y u v : ℕ} (ht : 0 < t) (hx : x ≤ u*t) (hy : y ≤ v*t) :
    4*x+y+4 ≤ (4*u+v+4)*t := by
  nlinarith only [ht,hx,hy]

theorem aggregateTime {s t x y u v : ℕ} (hs : 0 < s) (ht : 0 < t)
    (hx : x ≤ u*s*t) (hy : y ≤ v*s*t) : 4*x+y+4 ≤ (4*u+v+4)*s*t := by
  rw [Nat.mul_assoc] at hx hy ⊢
  exact aggregate (Nat.mul_pos hs ht) hx hy

theorem rowSpace (hn : 2^32 ≤ N) :
    (Codec.rowTables.pack (queryRows N)).length ≤ (4*widthFactor+(6*(orders+1)+7)+4)*(N+1) := by
  rw [rowSize]
  exact aggregate (show 0 < N+1 from Nat.succ_pos N) (cubeLength hn) (CenterValues.size N)

theorem rowTime (hn : 2^32 ≤ N) : rowCost N ≤ (4*(18*budget)+(14*(orders+1)+3)+4)*(N+1)*precision N := by
  exact aggregateTime (show 0 < N+1 from Nat.succ_pos N) (precisionPos N) (cubeTime hn) (CenterValues.cost N)
end
end Cubes
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
