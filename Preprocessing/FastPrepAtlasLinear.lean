import FastPrepAtlasArea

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

theorem precisionCost (hn : 2 ≤ N) : 2^precision N ≤ 4*N := by
  have hp := Nat.clog_pos (by decide : 1 < 2) (show 2 ≤ N+2 by omega)
  have ht := Nat.pow_pred_clog_lt_self 2 (show 1 < N+2 by omega)
  unfold precision
  rw [← Nat.succ_pred_eq_of_pos hp,pow_succ]
  omega

theorem dyadic {p r f : ℕ} (h : r^8*f^4 ≤ 2^(8+13*p/15)) (hp : 2^p ≤ 4*N) :
    (p+1)^4*(r^8*f^4) ≤ 2^8*30^4*4*N := by
  rw [pow_add] at h
  apply le_trans (Nat.mul_le_mul_left _ h)
  rw [← Nat.mul_assoc,Nat.mul_comm _ (2^8),Nat.mul_assoc]
  apply le_trans (Nat.mul_le_mul_left _ ((Nodal.slack p).trans (Nat.mul_le_mul_left _ hp)))
  exact le_of_eq (by ring)

def density := volumeFactor*(2^8*30^4*4)
noncomputable def scale := (factor+25)*density

theorem joinRate {b c a d : ℕ} (h : a ≤ b*c) (g : c ≤ d*N) : a ≤ b*d*N := by
  rw [Nat.mul_assoc]
  exact h.trans (Nat.mul_le_mul_left _ g)

theorem volumeLinear (hn : 2 ≤ N) : volume N ≤ density*N := by
  unfold density
  exact joinRate (volumeBase N) (dyadic (Line.dyadicCost N) (precisionCost hn))

theorem totalBound (hn : 2^32 ≤ N) : total N ≤ scale*N := by
  unfold scale
  exact joinRate (time N) (volumeLinear (by omega))

end Atlas
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
