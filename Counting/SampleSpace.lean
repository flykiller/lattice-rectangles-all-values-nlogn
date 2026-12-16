import SampleQuery
import PaperGeometry
noncomputable section
namespace Rectangles.Analysis.Line.Nodal
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N : ℕ}

def leafColumns := 1 + ∑ d ∈ range orders, ∑ _j ∈ range (d+1), (2:ℕ)
def leafEntries (N : ℕ) (w : Bool) :=
  ∑ k ∈ leafKeys N, ((tipsTable N k).size +
    ∑ d ∈ range orders, ∑ j ∈ range (d+1),
      ((leafColumn N k w false d j).size + (leafColumn N k w true d j).size))

theorem leafSpaceBound (hn : 2 ≤ N) (w : Bool) :
    leafEntries N w ≤ keyConstant*leafColumns*3*2048*N := by
  have he : leafEntries N w = (leafKeys N).card * (leafColumns*(leafM N+1)) := by
    unfold leafEntries leafColumns
    simp only [tipsTable,leafColumn,scanSize,add_mul,sum_mul,one_mul,two_mul,sum_const,
      card_range,smul_eq_mul,mul_assoc]
  have hr : 1 ≤ rad N := Nat.one_le_pow _ _ (by decide)
  have hm : leafM N+1 ≤ 3*rad N^2 := by
    have hh : leafM N ≤ 2*rad N^2 := (levels N).2.2.2
    have : 1 ≤ rad N^2 := one_le_pow₀ hr
    omega
  rw [he]
  refine (Nat.mul_le_mul (leafKeyCount N) (Nat.mul_le_mul_left leafColumns hm)).trans ?_
  exact (show keyConstant*rad N^8*(leafColumns*(3*rad N^2)) =
    keyConstant*leafColumns*3*rad N^10 by ring).le.trans
    ((Nat.mul_le_mul_left _ (tenthBound hn)).trans_eq (by ring))

theorem slack (p : ℕ) : (p+1)^4*2^(13*p/15) ≤ 30^4*2^p := by
  have h : p+1 ≤ 30*2^(p/30) := by
    have ht : p/30 < 2^(p/30) := Nat.lt_two_pow_self
    omega
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 4)).trans ?_
  rw [mul_pow,← pow_mul,mul_assoc,← pow_add]
  exact Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by decide) (by omega))

def bankConstant (M : ℕ) := 81*(81*6*192*193)*(wideRealZ*wideZ M)^2*2^8*30^4*4

theorem catalogueLinear {ι : Type} (I : Finset ι) (M : ℕ)
    (F : ι → ℕ × ℕ → VecZ × VecZ → FieldZ) (hn : 2 ≤ N) :
    catalogueSize I N M F ≤ I.card * (bankConstant M*N) := by
  let p := precision N
  have h1 : dimCount N ≤ 9*(p+1) := by unfold dimCount p; omega
  have h2 : 2^p ≤ 4*N := by
    have hp := Nat.clog_pos (by decide : 1 < 2) (show 2 ≤ N+2 by omega)
    have ht := Nat.pow_pred_clog_lt_self 2 (show 1 < N+2 by omega)
    unfold p precision
    rw [← Nat.succ_pred_eq_of_pos hp,pow_succ]; omega
  refine (catalogueBound I N M F).trans (Nat.mul_le_mul_left _ ?_)
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 2)).trans ?_
  let c := 81*(81*6*192*193)*(wideRealZ*wideZ M)^2*2^8
  calc
    _ = c*((p+1)^4*2^(13*p/15)) := by unfold c p; rw [pow_add]; ring
    _ ≤ c*(30^4*(4*N)) := Nat.mul_le_mul_left _ ((slack p).trans (Nat.mul_le_mul_left _ h2))
    _ = _ := by unfold bankConstant c; ring

def rankEntries (N M : ℕ) (frames : ℕ × ℕ → VecZ × VecZ → FrameZ) :=
  ∑ z ∈ shapeCodes N, ∑ k ∈ keysZ N M, ∑ c ∈ orderCodes (2^z.1) (2^z.2),
    let F := frames z k
    (counts (mark F) (permZ (2^z.1) (2^z.2) c)).toArray.size +
      (reservedList (2^z.1) (2^z.2) c F).toArray.size

theorem rankLinear (M : ℕ) (frames : ℕ × ℕ → VecZ × VecZ → FrameZ) (hn : 2 ≤ N) :
    rankEntries N M frames ≤ 2*(bankConstant M*N) := by
  let F : Unit → ℕ × ℕ → VecZ × VecZ → FieldZ := fun _ _ _ _ => 0
  have hh := catalogueLinear (univ : Finset Unit) M F hn
  simp only [catalogueSize,show (univ : Finset Unit) = {()} by decide,sum_singleton,card_singleton,
    one_mul,storeSize] at hh
  refine le_trans ?_ (Nat.mul_le_mul_left 2 hh)
  simp only [rankEntries,mul_sum]
  apply sum_le_sum
  intro z _
  apply sum_le_sum
  intro k _
  apply sum_le_sum
  intro c _
  conv_rhs => rw [columnZ,List.size_toArray,runningSize,permLength]
  exact (rankStorage _ _ c (frames z k)).trans (by omega)
end Rectangles.Analysis.Line.Nodal
