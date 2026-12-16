import FastTableCaps
import FastRadialFinal
import FastInterpNormalize
namespace Rectangles.Analysis.Digits.Fast.InterpWidth
open Line Line.Fixed Safe Far Level Transfer Finset _root_.Rectangles.Analysis.Tree
open CyclicRow.Width (VectorFits powSmall)
open Tensor (Cap)
open TransferWidth
open Series (Fraction)
open Nodal (orders)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Direct.sources LeafBank.material RegData.vector
variable {N s b l r i m a d n q c t k j L D h u e f : ℕ} {w p : Bool}

theorem magnitude {v : VecZ} (h : VectorFits L v) : Cap (Online.mag v) (L+1) :=
  ((absCap h.1).plus (absCap h.2)).enlarge (by omega)

theorem mass {v : Fin n → VecZ} (hn : Cap n L) (hv : ∀ i, VectorFits L (v i)) :
    Cap (Interp.mass n v) (L+(L+1)) := by
  rw [Interp.mass,Fin.sum_ofFn]
  refine le_trans (sum_le_sum (s:=univ) (g:=fun _ => 2^(L+1)) (fun i _ => magnitude (hv i))) ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact hn.times (le_refl _ : Cap (2^(L+1)) (L+1))

theorem storedCap (hl : 32 ≤ L) (hc : Cap orders L) (hb : Words.rowSigned N ≤ L) (hd : d = 1 ∨ d = 2)
    (p : Bool) : Cap (Online.seriesCap orders id (CyclicRow.cube orders N d rfl p)) (4*L) := by
  unfold Online.seriesCap Online.square CyclicRow.cube
  apply capTab #[]
  intro a
  apply capTab #[]
  intro i
  apply capTab #[]
  intro j
  apply capArray (0 : Words.Vector)
  intro k hk
  rw [CyclicRow.column,(Build.fillSpec ..).1,scanSize] at hk
  refine (hc.times (mass hc ?_)).enlarge (by omega)
  intro t
  have ha : a.val ≤ precision N := Nat.le_of_lt_succ a.isLt
  have hf := (CyclicRow.Width.columnFits rfl ha (Nat.le_of_lt_succ i.isLt)
    (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ hk) hd p t).1
  exact widen (e:=Words.rowSigned N-1) ⟨hf.1.le,hf.2.le⟩ (by omega)
