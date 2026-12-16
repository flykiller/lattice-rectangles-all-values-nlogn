import LineStrip
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset
open scoped Classical

theorem extremesExist (S : Finset ℕ) (h : 1 < S.card) :
    ∃ a b c, Extremes S a b c := by
  have hn := card_pos.mp (by omega : 0 < S.card)
  let a := S.min' hn
  have ha : a ∈ S := min'_mem S hn
  have he : (S.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
  have hb := mem_erase.mp (min'_mem _ he)
  exact ⟨a,_,_,ha,hb.2,max'_mem S hn,lt_of_le_of_ne (min'_le _ _ hb.2) hb.1.symm,
    fun i hi => ⟨min'_le _ _ hi,le_max' _ _ hi⟩,
    fun i hi hl => min'_le _ _ (mem_erase.mpr ⟨hl.ne',hi⟩)⟩

theorem smallRow (t : ℝ) (S : Finset ℕ) (h : S.card ≤ 1) : tryRow t S = [] := by
  rw [tryRow]
  split
  · rename_i hn
    have he : ¬(S.erase (S.min' hn)).Nonempty := by
      rw [← card_pos,card_erase_of_mem (min'_mem S hn)]
      omega
    exact dite_eq_right he
  · rfl

def stripValue (N s : ℕ) (w p : Bool) (S : Finset ℕ) :=
  match tryRow (angle N s) S with
  | [] => if h : S.Nonempty then targetRow N s w p (S.min' h) else 0
  | row::_ => arrayRow N s w p row

theorem completeStrip (N s l r : ℕ) (hl : 1 ≤ l) (hr : r ≤ N.sqrt)
    (hu : (r:ℝ)*depth N ≤ 1/(32*growthR N)) (hw : (r:ℝ)-l ≤ (growthR N)^2)
    (w p : Bool) :
    let S := strip (angle N s) (width N) l r
    evaluateRows N s w p (select N s (Icc l r)) (Icc l r) =
    stripValue N s w p S + ∑ i ∈ Icc l r \ S, targetRow N s w p i := by
  intro S
  by_cases h : 1 < S.card
  · obtain ⟨a,b,c,hx⟩ := extremesExist S h
    rw [used N s hl hr hu hw hx w p,stripValue,detected hx]
  · have he := smallRow (angle N s) S (le_of_not_gt h)
    change evaluateRows N s w p (tryRow (angle N s) S) _ = _
    rw [stripValue,he,evaluateRows]
    have hs : S ⊆ Icc l r := filter_subset _ _
    have hh : (if hn : S.Nonempty then targetRow N s w p (S.min' hn) else 0) =
        ∑ i ∈ S, targetRow N s w p i := by
      split
      · rename_i hn
        exact (sum_eq_single_of_mem (S.min' hn) (min'_mem S hn)
          (fun i hi hne => (hne (card_le_one.mp (le_of_not_gt h) _ hi _ (min'_mem S hn))).elim)).symm
      · rename_i hn
        simp [not_nonempty_iff_eq_empty.mp hn]
    exact (congrArg (· + ∑ i ∈ Icc l r \ S, targetRow N s w p i) hh |>.trans
      (by rw [add_comm,sum_sdiff hs])).symm
end Rectangles.Analysis.Line
