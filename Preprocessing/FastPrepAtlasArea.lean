import FastPrepAtlasTime

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 280000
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

theorem volumeBound {x y d r p l u f : ℕ} (hd : d ≤ 9*(p+1))
    (hx : x ≤ 3*(u*r^2*f)) (hy : y ≤ 3*(l*(p+1)*f)) :
    d*(d*(x*(y*(x*(y*r^4))))) ≤ (81*81*(u*l)^2)*((p+1)^4*(r^8*f^4)) := by
  refine le_trans (Nat.mul_le_mul hd (Nat.mul_le_mul hd (Nat.mul_le_mul hx
    (Nat.mul_le_mul hy (Nat.mul_le_mul hx (Nat.mul_le_mul_right _ hy)))))) ?_
  exact le_of_eq (by ring)

def volumeFactor := 81*81*(wideRealZ*wideZ globalCap)^2

theorem volumeBase (N : ℕ) :
    volume N ≤ volumeFactor*((precision N+1)^4*(Line.rad N^8*fineZ N^4)) := by
  have hr : 1 ≤ Line.rad N := Nat.one_le_pow _ _ (by decide)
  have hf : 1 ≤ fineZ N := Nat.one_le_pow _ _ (by decide)
  have hw : 1 ≤ wideZ globalCap := Nat.succ_pos _
  have hx : 1 ≤ rx N := Nat.mul_pos (Nat.mul_pos (by decide : 1 ≤ wideRealZ) (one_le_pow₀ hr)) hf
  have hy : 1 ≤ ry N := Nat.mul_pos (Nat.mul_pos hw (Nat.succ_pos _)) hf
  have hd : dimCount N ≤ 9*(precision N+1) := by unfold dimCount; omega
  exact volumeBound hd (Leaves.axisBound hx) (Leaves.axisBound hy)

end Atlas
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
