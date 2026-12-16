import FastCellOrder

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N : ℕ} 

namespace Cells.Corner
open Line Line.Fixed Level RegularCount Build Finset

structure Small (N : ℕ) (u : Box.Block) : Prop where
  length : u.order.size ≤ 2^precision N
  ranks : ∀ i, u.ranks.getD i 0 ≤ 2^precision N
  points : ∀ i, Bounded (precision N) (u.reserved.getD i (0,0))

theorem empty (N : ℕ) : Small N Box.empty := by
  refine ⟨Nat.zero_le _,?_,?_⟩
  · intro i
    simp [Box.empty]
  · intro i
    simp only [Box.empty,Array.getD_eq_getD_getElem?,Array.getElem?_empty,Option.getD_none]
    exact ⟨scalarZero _,scalarZero _⟩

theorem boundSearch (f : VecZ → Bool) (t : Array VecZ) (n i j : ℕ) (h : i ≤ j) :
    Box.search f t n i j ≤ j := by
  induction n generalizing i j with
  | zero => exact h
  | succ n ih =>
    rw [Box.search]
    split
    · dsimp only
      split
      · exact ih _ j (by omega)
      · exact (ih i _ (by omega : i ≤ (i+j)/2)).trans (by omega)
    · exact h

theorem rank (f : VecZ → Bool) (t : Array VecZ) : Box.rank f t ≤ t.size :=
  boundSearch _ _ _ _ _ (Nat.zero_le _)

theorem splitBound (f : VecZ → Bool) (xs : List VecZ) (a : ℕ) :
    ∀ r ∈ (splitRow f xs a).out.1, r ≤ a+xs.length := by
  induction xs generalizing a with
  | nil => simp [splitRow]
  | cons y ys ih =>
    simp only [splitRow,List.mem_cons,List.length_cons]
    intro r hr
    rcases hr with rfl|hr
    · omega
    · exact (ih _ _ hr).trans (by split <;> omega)

theorem atIndex {α : Type} {p : α → Prop} (v : Array α) (z : α) (hz : p z)
    (h : ∀ a ∈ v, p a) (i : ℕ) : p (v.getD i z) := by
  by_cases hi : i < v.size
  · rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hi,Option.getD_some]
    exact h _ (Array.getElem_mem hi)
  · rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (Nat.le_of_not_gt hi),Option.getD_none]
    exact hz

theorem computed (hn : 2^32 ≤ N) (z : Shape)
    (hz : (gridBox (2^z.1) (2^z.2)).card ≤ 192*Line.rad N^2)
    (n q b : ℕ) (W : Array ℕ) (k : Key) (c : OrderCode) :
    Small N (Catalogue.block n q b N W z k c) := by
  have hm := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (sizeDepth hn hz).2.2
  let t := Catalogue.arrange (2^z.1) (2^z.2) c
  have ht : t.Perm (gridBox (2^z.1) (2^z.2)).toList :=
    (List.mergeSort_perm _ _).trans (Catalogue.pointsPerm _ _)
  have hl : t.length ≤ 2^precision N :=
    ht.length_eq.trans_le ((Finset.length_toList _).trans_le hm)
  let f := Catalogue.marked N z k
  have h1 : 2^z.1 ≤ 2^precision N := by
    rw [gridCard] at hm
    exact (Nat.le_succ _).trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hm)
  have h2 : 2^z.2 ≤ 2^precision N := by
    rw [gridCard] at hm
    exact (Nat.le_succ _).trans
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hm)
  refine ⟨?_,?_,?_⟩
  · change t.toArray.size ≤ 2^precision N
    simpa using hl
  · change ∀ i, (splitRow f t 0).out.1.toArray.getD i 0 ≤ 2^precision N
    apply atIndex (p:=fun r ↦ r ≤ 2^precision N) _ _ (Nat.zero_le _)
    intro r hr
    rw [List.mem_toArray] at hr
    exact (splitBound f t 0 r hr).trans (by omega)
  · change ∀ i, Bounded (precision N) ((splitRow f t 0).out.2.toArray.getD i (0,0))
    apply atIndex (p:=RegularCount.Bounded (precision N)) _ _ ⟨scalarZero _,scalarZero _⟩
    intro v hv
    rw [List.mem_toArray,(splitSpec f t 0).2.1,List.mem_filter] at hv
    have hu := ht.mem_iff.mp hv.1
    rw [Finset.mem_toList,gridBox,mem_product,mem_Icc,mem_Icc] at hu
    exact ⟨scalarFromAbs (by omega),scalarFromAbs (by omega)⟩

end Cells.Corner
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
