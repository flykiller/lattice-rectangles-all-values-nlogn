import SparseProgram

noncomputable section
namespace Rectangles.Analysis.Digits.Sparse
open Line Finset Poles
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

-- Two passes over the denominators, one per pole order.
def indexChecks (N : ℕ) := 2 * visits N.sqrt
-- Each pole order has two components, and the same support for all units.
def terms (N : ℕ) :=
  4 * ∑ d ∈ Ico 1 (4*N.sqrt), (unitList d).length * (support N.sqrt d).length

theorem checksBound {N : ℕ} (hn : 2 ≤ N) :
    (indexChecks N : ℝ) ≤ 256*N*Real.log N := by
  rw [indexChecks,Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left (logBound hn) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem rowBound (N d : ℕ) :
    (support N.sqrt d).length ≤ (keys N.sqrt d).length ∧
    (keys N.sqrt d).length ≤ 16*N := by
  refine ⟨by rw [support,List.length_map]; exact List.length_filter_le _ _,?_⟩
  rw [countKeys]
  calc
    _ ≤ 4*N.sqrt*(4*N.sqrt) := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
    _ = 16*(N.sqrt*N.sqrt) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le N)

theorem perDenominator (N d : ℕ) :
    (unitList d).length * (support N.sqrt d).length ≤ 16*N := by
  have hd : (unitList d).length ≤ d := by
    rw [unitList,List.length_map,List.length_attach,residues]
    exact (List.length_filter_le _ _).trans_eq List.length_range
  refine (Nat.mul_le_mul hd (rowBound N d).1).trans ?_
  rw [countKeys,mul_left_comm]
  calc
    _ ≤ 4*N.sqrt*(4*N.sqrt) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ = 16*(N.sqrt*N.sqrt) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le N)

theorem termsBound (N : ℕ) : terms N ≤ 256*N*N.sqrt := by
  unfold terms
  refine (Nat.mul_le_mul_left 4 (sum_le_sum (fun d _ => perDenominator N d))).trans ?_
  rw [sum_const,Nat.card_Ico,smul_eq_mul]
  exact (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (Nat.sub_le _ _))).trans_eq (by ring)

theorem result {N : ℕ} (hn : 2 ≤ N) :
    (run N).size = N ∧
    (∀ i < N, (run N).getD i 0 = ((Geometry.rectangles (i+1)).card : ℤ)) ∧
    (indexChecks N : ℝ) ≤ 256*N*Real.log N ∧
    terms N ≤ 256*N*N.sqrt ∧
    (∀ d, (support N.sqrt d).length ≤ 16*N) ∧
    downstreamWork N ≤ 7462*N*(precision N+1) ∧
    downstreamCells N ≤ 284*N+130 := by
  obtain ⟨_,_,hw,hc,_⟩ := downstream hn
  exact ⟨(correct N).1,(correct N).2,checksBound hn,termsBound N,
    fun d => (rowBound N d).1.trans (rowBound N d).2,hw,hc⟩

end Rectangles.Analysis.Digits.Sparse
