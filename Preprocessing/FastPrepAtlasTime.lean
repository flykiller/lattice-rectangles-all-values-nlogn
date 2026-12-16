import FastPrepKeyActual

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

namespace Atlas
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  Sums.factor Sums.record page book

noncomputable def factor := 3*(2*Sums.factor*192+9)*192

theorem rowRate {r F : ℕ} (hr : 1 ≤ r) :
    3*(F*(192*r^2)+F*(192*r^2)+9)*(192*r^2) ≤ 3*(2*F*192+9)*192*r^4 := by
  have hc : F*(192*r^2)+F*(192*r^2)+9 ≤ (2*F*192+9)*r^2 := by
    have := one_le_pow₀ (n := 2) hr
    rw [Nat.add_mul,← Nat.mul_assoc F,Nat.mul_assoc 2 F 192,
      Nat.mul_assoc 2]
    omega
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hc)).trans_eq
  ring

theorem rowBound (N : ℕ) : rowTime N ≤ factor*Line.rad N^4 :=
  rowRate (Nat.one_le_pow _ _ (by decide : 0 < (2:ℕ)))

def unitArea (N d : ℕ) := axisCount (rx N)*(axisCount (ry N)*d)

theorem planeBound {t : ℕ} (h : t ≤ K*L) (hl : 1 ≤ L) :
    planeTime N t ≤ (K+8)*unitArea N L := by
  have hy : 1 ≤ axisCount (ry N) := Nat.succ_pos _
  exact Cubes.timeStep (Nat.succ_pos _) (Nat.mul_pos hy hl) (Cubes.timeStep hy hl h)

theorem areaPos (hl : 1 ≤ L) : 1 ≤ unitArea N L :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.succ_pos _) hl)

def volume (N : ℕ) :=
  dimCount N*(dimCount N*unitArea N (unitArea N (Line.rad N^4)))

theorem time (N : ℕ) : total N ≤ (factor+25)*volume N := by
  have hr : 1 ≤ Line.rad N^4 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by decide))
  exact shapeRate (planeBound (planeBound (rowBound N) hr) (areaPos hr)) (areaPos (areaPos hr))

end Atlas
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
