import FastPrepPathFlat
import FastStripChart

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


namespace Charts
variable {ι : Type} {E : α → ι → ℤ}
variable {u' v' : α → VecZ} {a' D' : α → ℤ} {m' s' l' r' : α → ℕ}
variable {C' : α → ChartZ}
open Cells.Setup.Frame

variable {C : ChartZ} {D d l b : ℕ} {d' e' i' j' : α → ℕ}
open Transfer

def shape (C : ChartZ) : Build.Shape := (Nat.clog 2 C.s.A,Nat.clog 2 C.s.B)

structure Fits (N : ℕ) (C : ChartZ) : Prop where
  good : shape C ∈ shapeCodes N
  first : C.s.A = 2^(shape C).1
  second : C.s.B = 2^(shape C).2

theorem Fits.swap (h : Fits N C) : Fits N (transposeZ C) := by
  refine ⟨?_,h.second,h.first⟩
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp h.good
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp ha
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj,hi⟩,?_⟩
  rw [gridCard] at hb
  rw [gridCard,Nat.mul_comm]
  exact hb

theorem dyadic {x y : ℝ} (h : 0 < extentZ x y) :
    extentZ x y = 2^Nat.clog 2 (extentZ x y) := by
  rw [(dyadicExtent h).2.1,Nat.clog_pow _ _ (by decide)]

theorem fits (hm : 0 < m) (hk : m ≤ 2*N.sqrt)
    (hf : Strip.flat (Strip.chart N i m l j) ≠ true) :
    Fits N (Strip.chart N i m l j) := by
  rw [Strip.chartEq hm hk] at hf ⊢
  let c := tileChart N i m l j
  have ha : 0 < c.s.A := Nat.pos_of_ne_zero (fun h ↦ hf (decide_eq_true (Or.inl h)))
  have hb : 0 < c.s.B := Nat.pos_of_ne_zero (fun h ↦ hf (decide_eq_true (Or.inr h)))
  have hu : c.s.A = 2^(shape c).1 := dyadic ha
  have hv : c.s.B = 2^(shape c).2 := dyadic hb
  have ht : (gridBox c.s.A c.s.B).card ≤ 192*Line.rad N^2 := tileSpace hm hk ha hb
  rw [hu,hv,gridCard] at ht
  refine ⟨Pages.member (shapeIndex ?_) (shapeIndex ?_) ht,hu,hv⟩
  · exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans ht)
  · exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans ht)

end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
