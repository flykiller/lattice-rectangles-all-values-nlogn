import NodeAngle
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
open Geometry
def indicesOf (N t : ℕ) : Job → Finset ℕ
  | .whole x y => Ioc x y
  | .focused k l r => cluster N t k l r

def atAngle (N : ℕ) (x : ℝ) (w p : Bool) (S : Finset ℕ) :=
  ∑ b ∈ S, wt N p b * kernel w (rawPhase N x b)

theorem jobAngleEq {m : ℕ} (hb : 0 < bins N m) (t : ℕ) (w p : Bool) (q : Job) (j : Fin 94) :
    runJob N t m w p q j = atAngle N (nodeAngle N t m j) w p (indicesOf N t q) := by
  cases q <;> simp only [runJob,indicesOf,nodeValues,Finset.sum_apply,Pi.smul_apply,Function.comp_apply,
    smul_eq_mul,nodeTerm hb,atAngle]

theorem nodePow (hn : 2 ≤ N) :
    2^nodeBits N ≤ N^9 * 2^(92+matrixBits) := by
  have he := Nat.pow_pred_clog_lt_self 2 (show 1 < N+2 by omega)
  have hp := Nat.clog_pos (by decide : 1 < 2) (show 2 ≤ N+2 by omega)
  have h : 2^(precision N) ≤ 2^2*N := by
    have hh : 2^(precision N) = 2^(Nat.clog 2 (N+2)).pred * 2 := by
      rw [← pow_succ]; exact congrArg (fun t : ℕ => 2^t) (Nat.succ_pred_eq_of_pos hp).symm
    omega
  calc
    _ ≤ 2^(9*precision N+74+matrixBits) := pow_le_pow_right₀ (by decide) (nodeLinear hn)
    _ = (2^precision N)^9 * 2^(74+matrixBits) := by
      rw [← pow_mul,← pow_add]; congr 1; omega
    _ ≤ (2^2*N)^9 * 2^(74+matrixBits) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 9)
    _ = N^9 * 2^(92+matrixBits) := by
      rw [mul_pow,← pow_mul,mul_comm _ (N^9),mul_assoc,← pow_add]; congr 2; omega

theorem nodeTarget (hn : 2^32 ≤ N) (hc : matrixBits ≤ 132) :
    ((N:ℝ)^16)⁻¹ ≤ stepSize (nodeBits N) := by
  have hh : 2^(92+matrixBits) ≤ N^7 := by
    refine le_trans ?_ (Nat.pow_le_pow_left hn 7)
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by decide) (by omega)
  have he := (nodePow (by omega : 2 ≤ N)).trans (Nat.mul_le_mul_left _ hh)
  rw [← pow_add] at he
  unfold stepSize
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast he)

theorem nodeAsymptotic (hn : 2 ≤ N) (hc : 2^(92+matrixBits) ≤ N) :
    ((N:ℝ)^10)⁻¹ ≤ stepSize (nodeBits N) := by
  have he := (nodePow hn).trans (Nat.mul_le_mul_left _ hc)
  rw [← pow_succ] at he
  unfold stepSize
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast he)

theorem targetCorrect {R : Reader} (hN : 2^32 ≤ N) (hc : matrixBits ≤ 132)
    (h : ∀ t m w p j i, ‖R t m w p j i - runJob N t m w p j i‖ ≤ ((N:ℝ)^16)⁻¹)
    (hn : n ≤ N) : readerCount R N n = ((rectangles n).card : ℤ) := by
  exact readerCorrect (fun t m w p j i => (h t m w p j i).trans (nodeTarget hN hc)) hn

end Rectangles.Analysis.Line
