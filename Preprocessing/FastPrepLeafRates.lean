import FastPrepLeafAxes

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 176000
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

variable {D K : ℕ}

theorem stripSpace (N : ℕ) (d : Fin orders) :
    stripLength N d.val ≤ 11*orders*(Short.width N+1) := by
  have ht : len N + len N + 1 ≤ 9 * (Short.width N+1) := by unfold len arrLen; omega
  apply (Cubes.lenStep (Nat.succ_pos d.val) (Nat.succ_pos _) ht).trans
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left 11 (Nat.mul_le_mul_right _ d.isLt)

theorem triangleSpace (N : ℕ) :
    (∑ d : Fin orders, stripLength N d.val) ≤ orders * (11*orders*(Short.width N+1)) := by
  have h := Finset.sum_le_card_nsmul Finset.univ
    (fun d : Fin orders ↦ stripLength N d.val) _ (fun d _ ↦ stripSpace N d)
  simpa only [Finset.card_univ,Fintype.card_fin,smul_eq_mul] using h

theorem leafSpaceAux (m d u : ℕ) (hm : 0 < m) (hu : u ≤ d*(11*d*m)) :
    arrLen m 9 + (d+u+1)+1 ≤ (13+d+d*(11*d))*m := by
  unfold arrLen
  nlinarith only [hm,hu,Nat.le_mul_of_pos_right d hm]

theorem leafSpace (N : ℕ) :
    leafLen N ≤ (13+orders+orders*(11*orders))*(Short.width N+1) :=
  leafSpaceAux _ _ _ (Nat.succ_pos _) (triangleSpace N)

theorem leafTimeAux (m d p : ℕ) (hm : 0 < m) (hp : 0 < p) :
    5*m+1+(d*(d*(((p+4)*m+1)+((p+4)*m+1)+1)+2)+2)+1 ≤
      (9+d*(13*d+2))*(m*p) := by
  have ha := Nat.le_mul_of_pos_right m hp
  have hb : (p+4)*m+1+((p+4)*m+1)+1 ≤ 13*(m*p) := by nlinarith only [ha,hm]
  have hc : d*(((p+4)*m+1)+((p+4)*m+1)+1)+2 ≤ (13*d+2)*(m*p) := by
    nlinarith only [Nat.mul_le_mul_left d hb,ha,hm]
  nlinarith only [Nat.mul_le_mul_left d hc,ha,hm]

theorem leafRate (N : ℕ) :
    leafTime N ≤ (9+orders*(13*orders+2))*((Short.width N+1)*precision N) :=
  leafTimeAux _ _ _ (Nat.succ_pos _) (precisionPos N)

end
end Leaves
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
