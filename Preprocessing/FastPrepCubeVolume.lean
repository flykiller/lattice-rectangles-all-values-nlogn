import FastPrepCubeBuild

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 230000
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

def volume (N : ℕ) := height N * (axis N * (axis N * (N.sqrt+1)))
def budget := 80*515^2*orders

theorem volumeBound (hn : 2^32 ≤ N) : volume N ≤ budget*N := by
  apply le_trans _ (CyclicRow.linearSizeAux orders N rfl hn)
  rw [CyclicRow.touchesEq]
  change height N * (axis N * (axis N * (N.sqrt+1))) ≤
    4*height N*axis N^2*(N.sqrt+1)*orders
  have he : height N * (axis N * (axis N * (N.sqrt+1))) ≤
      4*height N*axis N^2*(N.sqrt+1) := by
    rw [show 4*height N*axis N^2*(N.sqrt+1) =
      4*(height N * (axis N * (axis N * (N.sqrt+1)))) by ring]
    exact Nat.le_mul_of_pos_left _ (by decide)
  exact he.trans (Nat.le_mul_of_pos_right _ Fixed.sizePos)

theorem lenStep (ha : 0 < a) (hd : 0 < d) (hb : b ≤ K*d) :
    arrLen a b ≤ (K+2)*(a*d) := by
  have ht := Nat.mul_le_mul_left a hb
  have hh := Nat.le_mul_of_pos_right a hd
  rw [arrLen]
  nlinarith only [ht,hh,ha]

theorem timeStep (ha : 0 < a) (hd : 0 < d) (hb : b ≤ K*d) :
    arrTime a b ≤ (K+4)*(a*d) := by
  have ht := Nat.mul_le_mul_left a hb
  have hh := Nat.le_mul_of_pos_right a hd
  rw [arrTime]
  nlinarith only [ht,hh,ha]

theorem volumeSize (N : ℕ) : totalLen N ≤ (vectorLength+8)*volume N := by
  have ha : 0 < axis N := Nat.succ_pos _
  have hb : 0 < height N := Nat.succ_pos _
  have hs : segLen N ≤ (vectorLength+2)*(N.sqrt+1) := by
    unfold segLen arrLen
    nlinarith
  have hp := lenStep ha (Nat.succ_pos _) hs
  have hq := lenStep ha (Nat.mul_pos ha (Nat.succ_pos _)) hp
  exact lenStep hb (Nat.mul_pos ha (Nat.mul_pos ha (Nat.succ_pos _))) hq

theorem volumeTime (N : ℕ) : totalTime N ≤ (precision N+17)*volume N := by
  have ha : 0 < axis N := Nat.succ_pos _
  have hb : 0 < height N := Nat.succ_pos _
  have hs : segTime N ≤ (precision N+5)*(N.sqrt+1) := by
    unfold segTime
    nlinarith
  have hp := timeStep ha (Nat.succ_pos _) hs
  have hq := timeStep ha (Nat.mul_pos ha (Nat.succ_pos _)) hp
  exact timeStep hb (Nat.mul_pos ha (Nat.mul_pos ha (Nat.succ_pos _))) hq

end
end Cubes
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
