import NodeTarget
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
def sidePow (N : ℕ) := 2^Nat.clog 2 N.sqrt
def scheduledPairs (S m : ℕ) := (range (S/m) ×ˢ range (S*m/2)).card

theorem sidePowSquare (N : ℕ) : sidePow N ^ 2 ≤ 4*N+1 := by
  by_cases hh : 1 < N.sqrt
  · have hp := Nat.clog_pos (by decide : 1 < 2) hh
    have hl := Nat.pow_pred_clog_lt_self 2 hh
    have he : sidePow N ≤ 2*N.sqrt := by
      unfold sidePow
      rw [← Nat.succ_pred_eq_of_pos hp,pow_succ]
      omega
    refine (Nat.pow_le_pow_left he 2).trans ?_
    rw [mul_pow]
    have hx : N.sqrt^2 ≤ N := by simpa [sq] using Nat.sqrt_le N
    omega
  · have h : N.sqrt ≤ 2^0 := by omega
    have hz : Nat.clog 2 N.sqrt = 0 := Nat.eq_zero_of_le_zero ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h)
    simp [sidePow,hz]

theorem pairCountLevel (N m : ℕ) : scheduledPairs (sidePow N) m ≤ 2*N := by
  let S := sidePow N
  have hh : 2*scheduledPairs S m ≤ S^2 := by
    rw [scheduledPairs,card_product,card_range,card_range]
    calc
      _ = S/m*(S*m/2*2) := by ring
      _ ≤ S/m*(S*m) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
      _ = S/m*m*S := by ring
      _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
  have he := hh.trans (sidePowSquare N)
  change scheduledPairs S m ≤ _
  omega

def intervalCalls (N x y z : ℕ) :=
  let S := sidePow N
  4*37*2*(scheduledPairs S x + scheduledPairs S y + scheduledPairs S z)

theorem paperCalls (N x y z : ℕ) : intervalCalls N x y z ≤ 1776*N := by
  unfold intervalCalls
  dsimp only
  linarith only [pairCountLevel N x,pairCountLevel N y,pairCountLevel N z]

def vectorWork (R : Reader) (N : ℕ) (cost : ℕ → ℕ) :=
  ∑ j ∈ range (readerJobs R N), cost j

theorem workBound (hn : 2^32 ≤ N) (R : Reader) (cost : ℕ → ℕ) (c : ℕ)
    (h : ∀ j < readerJobs R N, cost j ≤ c*precision N) :
    vectorWork R N cost ≤ 18944000*c*N*precision N := by
  have hh := (readerJobsEq R N).le.trans (jobSharp hn)
  refine (sum_le_sum (s:=range (readerJobs R N)) (fun j hj => h j (mem_range.mp hj))).trans ?_
  rw [sum_const,card_range,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ hh).trans_eq (by ring)

end Rectangles.Analysis.Line
