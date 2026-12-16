import NodeScale
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
def leafVisits (N : ℕ) :=
  ∑ i ∈ range (N.sqrt/leafM N), ∑ _k ∈ range (bins N (localScale N (leafM N))),
    ∑ j ∈ range (jobCount N (leafM N) none),
      match jobAt N (i*leafM N) ((i+1)*leafM N) none j with
      | .whole x y => (Ioc x y).card
      | .focused _ _ _ => 0

theorem visitEq (N : ℕ) :
    leafVisits N = N.sqrt/leafM N * leafM N * (16*N.sqrt*localScale N (leafM N)) := by
  have hp : 0 < leafM N := (balanced N).pos
  simp only [leafVisits,jobCount,Nat.div_self hp,sum_range_one,jobAt,wholeAt,Nat.card_Ioc,
    zero_mul,zero_add,one_mul,add_zero,Nat.add_sub_cancel_left,sum_const,card_range,smul_eq_mul,bins]
  ring

theorem visitLower (hn : 2^32 ≤ N) : 1024*N*rad N^2 ≤ leafVisits N := by
  have h := (scaleFacts hn).1
  unfold baseScale at h
  have hl : leafM N ≤ 2*rad N^2 := (levels N).2.2.2
  have hp : 0 < leafM N := (balanced N).pos
  have ht := Nat.mod_add_div N.sqrt (leafM N)
  rw [mul_comm (leafM N)] at ht
  have hu : N.sqrt ≤ 2*(N.sqrt/leafM N*leafM N) := by
    have := Nat.mod_lt N.sqrt hp
    omega
  have hk : 1 ≤ N.sqrt := by omega
  have hb : N < (N.sqrt+1)*(N.sqrt+1) := Nat.sqrt_lt.mp (Nat.lt_succ_self _)
  have hc : N ≤ 4*(N.sqrt*N.sqrt) := by nlinarith
  have hm : 512*rad N^2 ≤ localScale N (leafM N) := le_max_left _ _
  rw [visitEq]
  calc
    _ ≤ 1024*(4*(N.sqrt*N.sqrt))*rad N^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
    _ = N.sqrt*(16*N.sqrt*(256*rad N^2)) := by ring
    _ ≤ (2*(N.sqrt/leafM N*leafM N))*(16*N.sqrt*(256*rad N^2)) := Nat.mul_le_mul_right _ hu
    _ = (N.sqrt/leafM N*leafM N)*(16*N.sqrt*(512*rad N^2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)

theorem directExceeds (C M : ℕ) : ∃ N ≥ M, C*N*precision N < leafVisits N := by
  let q := C+M+4
  let N := 2^(10*q)
  have hq : 4 ≤ q := by unfold q; omega
  have hm : M ≤ q := by unfold q; omega
  have hc : C ≤ q := by unfold q; omega
  have hp : q < 2^q := Nat.lt_two_pow_self
  have hn : 2^40 ≤ N := pow_le_pow_right₀ (by decide) (by omega)
  have hr : 2^q ≤ N := pow_le_pow_right₀ (by decide) (by omega)
  have hu : precision N ≤ 10*q+1 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_succ]; change N+2 ≤ N*2; omega
  have hd : 10*q ≤ precision N := by
    have he : 2^(10*q) ≤ 2^precision N := (show N ≤ N+2 by omega).trans (Nat.le_pow_clog (by decide) _)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he
  have hx : 2^q ≤ rad N := pow_le_pow_right₀ (by decide) (by omega : q ≤ (precision N+9)/10)
  have hy : C*precision N < 1024*rad N^2 := by
    have ht := Nat.mul_le_mul hc hu
    nlinarith [Nat.pow_le_pow_left (hp.le.trans hx) 2]
  refine ⟨N,by omega,lt_of_lt_of_le ?_ (visitLower (N:=N) (by omega))⟩
  exact (show C*N*precision N = N*(C*precision N) by ring).trans_lt
    ((Nat.mul_lt_mul_of_pos_left hy (by omega : 0 < N)).trans_eq (by ring))

end Rectangles.Analysis.Line
