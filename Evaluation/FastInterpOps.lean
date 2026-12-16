import FastInterpMeter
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
open Tensor (capOne capTwo capFour)
open Online
variable {z : Row}
attribute [local irreducible] CyclicRow.build tables digits

theorem operationsFit {x : Fraction} {A : Interp.MatrixZ n} {v : Fin n → VecZ}
    (hn : Cap n L) (ha : a ≤ L) (hb : b ≤ L)
    (hA : ∀ j i, VectorFits L (A j i)) (hv : ∀ i, VectorFits L (v i))
    (h : Trace n L a b x A v) :
    SafeOps (InterpWidth.width n L) (operations a b x A v) := by
  let D := InterpWidth.width n L
  have he : L ≤ D := by unfold D InterpWidth.width; omega
  have hg : L*n ≤ D := by unfold D InterpWidth.width; rw [add_mul]; omega
  have hw (j : ℕ) (hj : j ≤ n) : (L+1)*j ≤ D :=
    (Nat.mul_le_mul_left _ hj).trans (by unfold D InterpWidth.width; omega)
  apply appendOps
  · apply appendOps
    · apply flatOps
      intro j
      have hd : VectorFits (3*L+1) (Interp.dot n v (A j)) := by
        rw [Interp.dot,Fin.sum_ofFn]; exact h.partialDot j univ
      have hx : VectorFits L (x.re,x.im) := ⟨h.inputs.re,h.inputs.im⟩
      have hy := h.numerator _ j.isLt.le
      have hz := cmul hd hy
      have hj := Nat.mul_le_mul_left (L+1) (show j.val+1 ≤ n from j.isLt)
      rw [Nat.mul_succ] at hj
      have hk : 3*L+1+(L+1)*j.val+1 ≤ D := by unfold D InterpWidth.width; omega
      have ht := Nat.mul_le_mul_left L (Nat.sub_le n j.val)
      have hr := (h.denominator _ (Nat.sub_le n j.val)).up (ht.trans hg)
      unfold schedule
      dsimp only
      refine appendOps (appendOps (appendOps (appendOps ?_ ?_) ?_) ?_) ?_
      · exact flatOps (fun i => fourOps (widen (hv i) he) (widen (hA j i) he))
      · apply flatOps
        intro i
        have hi := i.isLt.le.trans j.isLt.le
        exact fourOps (widen (h.numerator _ hi) (hw _ hi)) (widen hx he)
      · exact powOps h.inputs.den (ht.trans hg) he
      · exact fourOps (widen hd (by unfold InterpWidth.width; omega)) (widen hy (hw _ j.isLt.le))
      · intro t hmem
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
        rcases hmem with rfl|rfl
        · exact ⟨hz.1.up hk,hr⟩
        · exact ⟨hz.2.up hk,hr⟩
    · exact powOps h.inputs.den hg he
  · have hh := h.denominator n le_rfl
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · exact ⟨hh.up hg,(smallNat hn).up he⟩
    · exact ⟨(powSmall (b+a)).up (by unfold InterpWidth.width; omega),
        (hh.prod (smallNat hn)).up (by unfold InterpWidth.width; rw [add_mul]; omega)⟩
