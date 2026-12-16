import FastPrepLeafRates
import LeafBudget

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 170000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Leaves
open Nodal (orders)
variable {l : ℕ} {a' i' j' k' : α → ℕ} {P' : α → LeafKey}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ WidthProof.factor
  LeafBank.values LeafBank.stored LeafBank.material LeafBank.expCode LeafBank.scaleDepth

open Cells.Setup.Frame (axisCount arrLen arrTime)
variable {a₁ a₂ a₃ : α → ℤ}
noncomputable section

def volume (N : ℕ) := axisCount (spanA N) *
  (axisCount (spanB N) * (axisCount (spanC N) * (Short.width N+1)))

def budget := Line.keyConstant*3*2048

theorem axisBound (ha : 1 ≤ a) : axisCount a ≤ 3*a := by unfold axisCount; omega

theorem volumeBound (hn : 2^32 ≤ N) : volume N ≤ budget*(N+1) := by
  have hr : 1 ≤ Line.rad N := Nat.one_le_pow _ _ (by decide)
  have hm : leafM N+1 ≤ 3*Line.rad N^2 := by
    have hh : leafM N ≤ 2*Line.rad N^2 := (levels N).2.2.2
    have : 1 ≤ Line.rad N^2 := one_le_pow₀ hr
    omega
  have ha : 1 ≤ 8193*Line.rad N^3 := by apply Nat.one_le_iff_ne_zero.mpr; positivity
  have hc : 1 ≤ 16385*Line.rad N^5 := by apply Nat.one_le_iff_ne_zero.mpr; positivity
  refine (Nat.mul_le_mul (axisBound ha) (Nat.mul_le_mul (axisBound (by decide : 1 ≤ 16385))
    (Nat.mul_le_mul (axisBound hc) hm))).trans ?_
  have ht := (Line.tenthBound (N := N) (by omega)).trans (Nat.mul_le_mul_left 2048 (Nat.le_succ N))
  refine le_trans ?_ ((Nat.mul_le_mul_left (Line.keyConstant*3) ht).trans_eq ?_)
  · unfold Line.keyConstant
    exact le_of_eq (by ring)
  · exact (Nat.mul_assoc _ _ _).symm

theorem volumeSize (N : ℕ) : cacheLen N ≤ (13+orders+orders*(11*orders)+6)*volume N := by
  have ha : 0 < axisCount (spanA N) := Nat.succ_pos _
  have hb : 0 < axisCount (spanB N) := Nat.succ_pos _
  have hc : 0 < axisCount (spanC N) := Nat.succ_pos _
  have ht := Cubes.lenStep hc (Nat.succ_pos _) (leafSpace N)
  have hu := Cubes.lenStep hb (Nat.mul_pos hc (Nat.succ_pos _)) ht
  exact Cubes.lenStep ha (Nat.mul_pos hb (Nat.mul_pos hc (Nat.succ_pos _))) hu

theorem volumeTime (N : ℕ) : cacheTime N ≤ (9+orders*(13*orders+2)+12)*(volume N*precision N) := by
  have ha : 0 < axisCount (spanA N) := Nat.succ_pos _
  have hb : 0 < axisCount (spanB N) := Nat.succ_pos _
  have hc : 0 < axisCount (spanC N) := Nat.succ_pos _
  have hs : 0 < (Short.width N+1)*precision N := Nat.mul_pos (Nat.succ_pos _) (precisionPos N)
  have ht := Cubes.timeStep hc hs (leafRate N)
  have hu := Cubes.timeStep hb (Nat.mul_pos hc hs) ht
  rw [volume,Nat.mul_assoc (axisCount (spanA N)),Nat.mul_assoc (axisCount (spanB N)),
    Nat.mul_assoc (axisCount (spanC N))]
  exact Cubes.timeStep ha (Nat.mul_pos hb (Nat.mul_pos hc hs)) hu

end
end Leaves
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
