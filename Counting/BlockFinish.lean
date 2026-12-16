import BlockRoll
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
variable {d D m r : ℕ} {w p : Bool} {T : Rows} {xs : List ℕ}

theorem clusterError (hn : 2^32 ≤ N) (hm : 0 < m) (ht : m ≤ ceilingScale N)
    (hb : baseScale N ≤ m) (hl : l ≤ N.sqrt) (hr : r ≤ N.sqrt) (hw : r-l ≤ 2*rad N*m)
    (s : ℕ) (w p : Bool) :
    ‖nearResult N s m l r w p - ∑ i ∈ cluster N s m l r, targetRow N s w p i‖ ≤
      (cluster N s m l r).card*(tolerance N s/N.sqrt) := by
  have hg := suitableFrom (readyFrom hn) hb
  have hN : 2 ≤ N := by omega
  unfold nearResult cluster
  split
  · rename_i hf
    have hx : 0 < growthR N := by unfold growthR; positivity
    have hh : (uniformPlan N m).H ≤ 1/(512*growthR N) :=
      hg.1.trans (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
    have hd : 0 ≤ depth N := by unfold depth; positivity
    have hu := (mul_le_mul_of_nonneg_right (show (r:ℝ) ≤ N.sqrt by exact_mod_cast hr) hd).trans hg.2
    exact flatError hN hr hm (ht.trans (capBound N)) hw hf hh
      (hu.trans (one_div_le_one_div_of_le (by positivity) (by linarith))) w p
  · rename_i hf
    exact catalogueBudget hN hm ht hl hr (suitableBox hg hr hw hf) w p

def rollRead (N s d D m : ℕ) (w p : Bool) (T : Rows) (b : ℕ) :=
  if b/D*D = b then 0 else
    stackEval N s ((T.getD (b/d) #[]).getD (cellNumber N s m) []) +
      nearResult N s m (b/D*D) b w p

theorem rollReadBound (hn : 2^32 ≤ N) (hm : 0 < m) (ht : m ≤ ceilingScale N)
    (hb : baseScale N ≤ m) (hs : s < grid N) (hr : b ≤ N.sqrt) (hd : d ∣ b)
    (hw : b-b/D*D ≤ 2*rad N*m) (h : rowOK N d D m w p xs T) :
    ‖rollRead N s d D m w p T b - segment (targetRow N s w p) (b/D*D) b‖ ≤ wideTol N s := by
  rw [rollRead]
  split
  · rename_i he
    simpa [he,Tree.segment] using (widePos N s).le
  · rename_i he
    have hl := Nat.div_mul_le_self b D
    have hp : 0 < b := Nat.pos_of_ne_zero (fun hz => he (by simp [hz]))
    have hx := (h s b hs hp hr hd).2
    rw [anchorEq he] at hx
    have hu : cluster N s m (b/D*D) b ⊆ Ioc (b/D*D) b := clusterWithin
    have hh := norm_add_le_of_le hx ((clusterError hn hm ht hb (hl.trans hr) hr hw s w p).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (tolWide N s) (by positivity)) (by positivity)))
    rw [← add_sub_add_comm,← add_mul,← Nat.cast_add] at hh
    unfold outside at hh
    unfold cluster at hu hh
    rw [sum_sdiff hu,card_sdiff_add_card_eq_card hu,Nat.card_Ioc] at hh
    refine hh.trans ?_
    have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (wideTol N s)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show b-b/D*D ≤ N.sqrt by omega)) (widePos _ _).le

end Rectangles.Analysis.Line
