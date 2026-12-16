import FastPrepPlanSize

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


namespace Charts
variable {ι : Type} {E : α → ι → ℤ}
variable {u' v' : α → VecZ} {a' D' : α → ℤ} {m' s' l' r' : α → ℕ}
variable {C' : α → ChartZ}
open Cells.Setup.Frame

variable {C : ChartZ} {D d l b : ℕ} {d' e' i' j' : α → ℕ}
open Transfer

theorem rowCount (N d : ℕ) : N.sqrt / d ≤ N :=
  (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)

theorem cells (hn : 2^32 ≤ N) :
    localSlots N (Level.width N 4) + localSlots N (Level.width N 3) +
      localSlots N (Level.width N 2) ≤ 393216*N :=
  localTotal hn

theorem space (hn : 2^32 ≤ N) : length N ≤ (51*393216+11)*N := by
  have hc := cells hn
  have a := rowCount N (Level.width N 4)
  have b := rowCount N (Level.width N 3)
  have c := rowCount N (Level.width N 2)
  simp only [length,sizeEq]
  omega

theorem timeBound {a b c u v z p : ℕ} (hn : 1 ≤ N) (hp : 1 ≤ p)
    (hc : a+b+c ≤ 393216*N) (hu : u ≤ N) (hv : v ≤ N) (hz : z ≤ N) :
    ((p+3)*a+4*u+1)+(((p+3)*b+4*v+1)+((p+3)*c+4*z+1)+1)+1 ≤
      (4*393216+17)*(N*p) := by
  have h := Nat.mul_le_mul (show p+3 ≤ 4*p by omega) hc
  rw [Nat.mul_add,Nat.mul_add,show 4*p*(393216*N) = 4*393216*(N*p) by ring] at h
  have := Nat.le_mul_of_pos_right N hp
  omega

theorem time (hn : 2^32 ≤ N) : total N ≤ (4*393216+17)*(N*precision N) := by
  simp only [total,timeEq]
  exact timeBound (by omega) (precisionPos N) (cells hn) (rowCount ..) (rowCount ..) (rowCount ..)

end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
