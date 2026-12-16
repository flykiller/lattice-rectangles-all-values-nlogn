import Exponential
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

noncomputable section
namespace Rectangles.Analysis.Spread
open Finset
open scoped Classical

def nodes (t : ℕ) := Icc (1-(t:ℤ)) t
def atNode (k : ℤ) := (k:ℝ)
def stencil (t : ℕ) (a x : ℝ) := interpolant (nodes t) atNode a x

theorem nodeCount (t : ℕ) : (nodes t).card = 2*t := by
  rw [nodes,Int.card_Icc]; omega

theorem nodeProd (t : ℕ) {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1) :
    |(Lagrange.nodal (nodes t) atNode).eval x| ≤ (t.factorial : ℝ)^2 := by
  rw [Lagrange.eval_nodal]
  induction t with
  | zero =>
    rw [show nodes 0 = ∅ by ext; simp [nodes]]
    simp
  | succ t ih =>
    have he : nodes (t+1) = insert (-(t:ℤ)) (insert ((t:ℤ)+1) (nodes t)) := by
      ext k; simp only [nodes,mem_Icc,mem_insert]; omega
    rw [he,prod_insert (by simp only [mem_insert,nodes,mem_Icc]; omega),
      prod_insert (by simp only [nodes,mem_Icc]; omega),abs_mul,abs_mul,Nat.factorial_succ]
    have h1 : |x - atNode (-(t:ℤ))| ≤ t+1 := by
      simp only [atNode,Int.cast_neg,Int.cast_natCast,sub_neg_eq_add,abs_of_nonneg
        (by positivity : 0 ≤ x+(t:ℝ))]
      linarith
    have h2 : |x - atNode ((t:ℤ)+1)| ≤ t+1 := by
      simp only [atNode,Int.cast_add,Int.cast_one,Int.cast_natCast]
      rw [abs_le]
      constructor <;> linarith
    push_cast
    refine (mul_le_mul h1 (mul_le_mul h2 ih (abs_nonneg _) (by positivity))
      (by positivity) (by positivity)).trans_eq ?_
    ring

theorem factorialRatio (t : ℕ) (ht : 0 < t) :
    (t.factorial:ℝ)^2 / (2*t).factorial ≤ 2*t / (4:ℝ)^t := by
  have he : (t.centralBinom:ℝ)*t.factorial*t.factorial = (2*t).factorial := by
    exact_mod_cast (show t.centralBinom*t.factorial*t.factorial = (2*t).factorial by
      simpa only [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.add_sub_cancel] using
        Nat.choose_mul_factorial_mul_factorial (n := 2*t) (k := t) (by omega))
  have hb : (4:ℝ)^t ≤ 2*t*(t.centralBinom:ℝ) := by
    exact_mod_cast Nat.four_pow_le_two_mul_self_mul_centralBinom t ht
  rw [div_le_div_iff₀ (by positivity) (by positivity),← he]
  exact (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq (by ring)

theorem stencilError {t : ℕ} (ht : 0 < t) {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1) (a : ℝ) :
    ‖osc a x - stencil t a x‖ ≤ 2*t*(|a|/2)^(2*t) := by
  have hv : Set.InjOn atNode ↑(nodes t) := fun i _ j _ h => Int.cast_injective h
  have h := oscillationError a x hv
  rw [nodeCount] at h
  refine h.trans ?_
  calc
    _ ≤ |a|^(2*t)*((t.factorial:ℝ)^2/(2*t).factorial) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (nodeProd t hl hu) (by positivity)) (by positivity)
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (factorialRatio t ht) (by positivity :
        (0:ℝ) ≤ |a|^(2*t))).trans_eq ?_
      rw [div_pow,pow_mul (2:ℝ),show (2:ℝ)^2 = 4 by norm_num]
      ring

#print axioms stencilError
end Rectangles.Analysis.Spread
