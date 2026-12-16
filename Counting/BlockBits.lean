import LineBitParams
import BlockNest
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
open Polynomial
def margin (N s : ℕ) := stepSize (workBits N)/(32*(1+Safe.total N s))
def wideTol (N s : ℕ) := tolerance N s + margin N s

theorem tolWide (N s : ℕ) : tolerance N s ≤ wideTol N s := by
  have := totalPos N s
  exact le_add_of_nonneg_right (by unfold margin stepSize; positivity)

theorem widePos (N s : ℕ) : 0 < wideTol N s := (tolPos N s).trans_le (tolWide N s)

theorem wideGain (N s : ℕ) :
    Safe.total N s*(8*wideTol N s) + Safe.total N s*(8*wideTol N s) ≤ stepSize (workBits N) := by
  have hp := totalPos N s
  have hq : 0 < stepSize (workBits N) := by unfold stepSize; positivity
  unfold wideTol tolerance margin
  field_simp
  linarith

theorem coeffBudget (hn : 2 ≤ N) (s : ℕ) :
    94*stepSize (coeffBits N) ≤ margin N s/N.sqrt := by
  have hp := totalPos N s
  have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have he : (N:ℝ) ≤ (2:ℝ)^precision N := by
    exact_mod_cast (show N ≤ 2^precision N from (Nat.le_add_right _ 2).trans (Nat.le_pow_clog (by decide) _))
  have hu : 94*32*(1+Safe.total N s)*N.sqrt ≤ (2:ℝ)^(3*precision N+12) := by
    calc
      _ ≤ 94*32*(N:ℝ)^3 := by linarith only [gainSum hn s]
      _ ≤ (2:ℝ)^12*((2:ℝ)^precision N)^3 :=
        mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) he 3) (by positivity) (by positivity)
      _ = _ := by rw [← pow_mul,← pow_add]; congr 1; omega
  rw [coeffBits,margin,stepSize,stepSize,pow_add]
  field_simp
  exact hu

def storedPoly (N : ℕ) (P : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ range 94, C (quant (coeffBits N) (P.coeff j)) * Polynomial.X^j

theorem storedZero (N : ℕ) : storedPoly N 0 = 0 := by
  have he : quant (coeffBits N) 0 = 0 := by apply Complex.ext <;> simp [quant,quantReal]
  simp [storedPoly,he]

theorem storedError (N : ℕ) {P : ℂ[X]} (hd : P.natDegree < 94) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(storedPoly N P).eval z - P.eval z‖ ≤ 94*stepSize (coeffBits N) := by
  rw [storedPoly,eval_finsetSum,eval_eq_sum_range' hd,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => stepSize (coeffBits N)) ?_).trans_eq (by simp))
  intro i _
  rw [eval_mul,eval_C,eval_pow,eval_X,← sub_mul,norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans (quantBound _ _)

end Rectangles.Analysis.Line
