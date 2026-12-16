import LeafEnds
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
theorem leafFarError (hN : 2^32 ≤ N) (hn : n ≤ leafM N) (hr : l+n ≤ N.sqrt)
    (s : ℕ) (w p : Bool) :
    let S := leafRest N s l n
    ‖leafSum N s l n w p - ∑ i ∈ S, targetRow N s w p i‖ ≤ S.card*(tolerance N s/N.sqrt) := by
  intro S
  rw [leafShift hn,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_sdiff.mp hi).1
  have hf : ¬ poleDigit N (leafKey N s l) (i-l) :=
    fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
  have he := leafError hN (by omega : i-l ≤ leafM N) hf w
  rw [Nat.add_sub_of_le hl.le] at he
  rw [leafApprox,Nat.add_sub_of_le hl.le,targetRow,← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (wtBound N p (hu.trans hr))).trans he

def leafRead (N s l n : ℕ) (w p : Bool) := leafNear N s l n w p + leafSum N s l n w p

theorem leafReadError (hN : 2^32 ≤ N) (hn : n ≤ leafM N) (hr : l+n ≤ N.sqrt)
    (s : ℕ) (w p : Bool) :
    ‖leafRead N s l n w p - segment (targetRow N s w p) l (l+n)‖ ≤ tolerance N s := by
  have hu : selected N s l n ⊆ Ioc l (l+n) := filter_subset _ _
  have he := norm_add_le_of_le (leafNearError hN hn hr s w p) (leafFarError hN hn hr s w p)
  unfold leafRest at he
  rw [← add_sub_add_comm,add_comm (∑ b ∈ selected N s l n, targetRow N s w p b),
      sum_sdiff hu,← add_mul,add_comm ((selected N s l n).card:ℝ),← Nat.cast_add,
      card_sdiff_add_card_eq_card hu,Nat.card_Ioc,Nat.add_sub_cancel_left] at he
  rw [leafRead,tipsEq hn]
  have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hp := tolPos N s
  refine he.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast (show n ≤ N.sqrt by omega) :
    (n:ℝ) ≤ N.sqrt) (by positivity)).trans_eq ?_)
  field_simp

def leafTail (N s : ℕ) (w p : Bool) (e : ℕ) :=
  let a := start (leafM N) e
  if e ≤ N.sqrt then leafRead N s a (e-a) w p else segment (targetRow N s w p) a e

theorem leafTailBound (hN : 2^32 ≤ N) (s : ℕ) (w p : Bool) (e : ℕ) :
    ‖leafTail N s w p e - segment (targetRow N s w p) (start (leafM N) e) e‖ ≤ tolerance N s := by
  have ha := startLe (leafM N) e
  have hm : 0 < leafM N := (balanced N).pos
  have hh : e-start (leafM N) e ≤ leafM N := by
    unfold start
    have := Nat.mod_add_div (e-1) (leafM N)
    rw [Nat.mul_comm (leafM N)] at this
    have := Nat.mod_lt (e-1) hm
    omega
  unfold leafTail
  dsimp only
  split
  · have he := leafReadError hN hh (l := start (leafM N) e) (by omega) s w p
    rwa [Nat.add_sub_of_le ha] at he
  · rw [sub_self,norm_zero]; exact (tolPos _ _).le

end Rectangles.Analysis.Line
