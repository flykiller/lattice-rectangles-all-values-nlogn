import LeafSize
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
def keyConstant : ℕ := (3*8193)*(3*16385)*(3*16385)

theorem leafKeyCount (N : ℕ) : (leafKeys N).card ≤ keyConstant*rad N^8 := by
  have hr : 1 ≤ rad N := Nat.one_le_pow _ _ (by decide)
  rw [leafKeys,card_product,card_product,card_product,card_singleton,mul_one]
  refine (Nat.mul_le_mul (Nat.mul_le_mul (axisSize (by apply Nat.one_le_iff_ne_zero.mpr; positivity))
    (axisSize (by decide))) (axisSize (by apply Nat.one_le_iff_ne_zero.mpr; positivity))).trans_eq ?_
  unfold keyConstant
  ring

theorem tenthBound (hn : 2 ≤ N) : rad N^10 ≤ 2048*N := by
  have he := Nat.pow_pred_clog_lt_self 2 (show 1 < N+2 by omega)
  have hp := Nat.clog_pos (by decide : 1 < 2) (show 2 ≤ N+2 by omega)
  have h : 2^(precision N) ≤ 2^2*N := by
    have hh : 2^(precision N) = 2^(Nat.clog 2 (N+2)).pred * 2 := by
      rw [← pow_succ]; exact congrArg (fun t : ℕ => 2^t) (Nat.succ_pred_eq_of_pos hp).symm
    omega
  rw [rad,← pow_mul]
  have hu := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
    (show (precision N+9)/10*10 ≤ precision N+9 by omega)
  rw [pow_add] at hu
  omega

def leafSpace (N : ℕ) (w : Bool) :=
  ∑ k ∈ leafKeys N, ((tipsTable N k).size +
    ∑ d ∈ range 94, ∑ j ∈ range (d+1),
      ((leafColumn N k w false d j).size + (leafColumn N k w true d j).size))

def leafWork (N : ℕ) :=
  ∑ _k ∈ leafKeys N, (leafM N + ∑ d ∈ range 94, ∑ _j ∈ range (d+1), (leafM N + leafM N))

theorem leafWorkSpace (N : ℕ) (w : Bool) : leafWork N ≤ leafSpace N w := by
  apply sum_le_sum
  intro k _
  simp only [tipsTable,leafColumn,scanSize]
  exact Nat.add_le_add (by omega) (sum_le_sum fun d _ => sum_le_sum fun j _ => by omega)

theorem leafSpaceExact (N : ℕ) (w : Bool) :
    leafSpace N w = (leafKeys N).card * (8931*(leafM N+1)) := by
  simp only [leafSpace,tipsTable,leafColumn,scanSize,sum_const,card_range,smul_eq_mul]
  have he : ∑ d ∈ range 94, (d+1) = 4465 := by
    rw [sum_add_distrib,sum_range_id,sum_const,card_range]; norm_num
  rw [← sum_mul,he]
  ring

theorem leafLinear (hn : 2 ≤ N) (w : Bool) :
    leafSpace N w ≤ (keyConstant*8931*3*2048)*N := by
  have hr : 1 ≤ rad N := Nat.one_le_pow _ _ (by decide)
  have hm : leafM N+1 ≤ 3*rad N^2 := by
    have hh : leafM N ≤ 2*rad N^2 := (levels N).2.2.2
    have : 1 ≤ rad N^2 := one_le_pow₀ hr
    omega
  rw [leafSpaceExact]
  refine (Nat.mul_le_mul (leafKeyCount N) (Nat.mul_le_mul_left 8931 hm)).trans ?_
  exact (show keyConstant*rad N^8*(8931*(3*rad N^2)) = keyConstant*8931*3*rad N^10 by ring).le.trans
    ((Nat.mul_le_mul_left _ (tenthBound hn)).trans_eq (by ring))

end Rectangles.Analysis.Line
