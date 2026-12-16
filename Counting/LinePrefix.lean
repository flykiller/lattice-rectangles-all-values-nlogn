import LineGrid
noncomputable section
namespace Rectangles.Analysis.Line
open Far Finset Polynomial
variable {B R : ℝ} {z : ℂ} {n : ℕ}

def item (v : Fin 94 → ℂ) (d k : ℕ) :=
  Lagrange.interpolate univ v (pole k d ∘ v)

def tab (v : Fin 94 → ℂ) (d : ℕ) (p : Bool) : ℕ → ℂ[X]
  | 0 => 0
  | k+1 => tab v d p k + (if p then ((k+1:ℕ):ℂ) else 1) • item v d (k+1)

def read (B R : ℝ) (z c e : ℂ) (d n : ℕ) :=
  let v := nodes B R (center B R z)
  c * (tab v d false n).eval z + e * (tab v d true n).eval z

theorem readEq (B R : ℝ) (z c e : ℂ) (d n : ℕ) :
    read B R z c e d n = ∑ i ∈ range n, (c+e*((i+1:ℕ):ℂ))*approx B R z (i+1) d := by
  induction n with
  | zero => simp [read,tab]
  | succ i ih =>
    rw [sum_range_succ,← ih]
    simp only [read,tab,eval_add,eval_smul,smul_eq_mul,ite_false,ite_true,Bool.false_eq_true,item,approx]
    ring

def side (B R : ℝ) (z β c e : ℂ) (d n : ℕ) :=
  (β^d)⁻¹ * read B R z c e d n
def exactSide (z β c e : ℂ) (d n : ℕ) :=
  ∑ i ∈ range n, (c+e*((i+1:ℕ):ℂ)) * ((β*(z+((i+1:ℕ):ℂ)))^d)⁻¹

theorem sideBound (hb : 0 < B) (hr : 1 ≤ R) (hs : B ≤ pivot z)
    (hz : -1/2 ≤ z.re) (β c e : ℂ) (d n : ℕ)
    (hw : ∀ i < n, ‖c+e*((i+1:ℕ):ℂ)‖ ≤ 1) :
    ‖side B R z β c e d n - exactSide z β c e d n‖ ≤
      2*(1/(2*R))^94 * ∑ i ∈ range n, (2/‖β*(z+((i+1:ℕ):ℂ))‖)^d := by
  rw [side,readEq,exactSide,mul_sum,← sum_sub_distrib,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i hi
  let k := i+1
  let w := c+e*(k:ℂ)
  have he : (β^d)⁻¹*(w*approx B R z k d) - w*((β*(z+k))^d)⁻¹ =
      (β^d)⁻¹ * (w*(approx B R z k d - pole k d z)) := by
    rw [mul_pow,mul_inv,pole]
    ring
  rw [he,norm_mul,norm_mul]
  have hw' : ‖w‖ ≤ 1 := hw _ (mem_range.mp hi)
  refine (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) hw').trans
    (pointError hb hr hs hz (show 1 ≤ k by omega) d)) (norm_nonneg _)).trans_eq ?_
  rw [norm_inv,norm_pow,norm_mul,div_pow,mul_pow,div_pow]
  simp only [div_eq_mul_inv,mul_inv,k]
  ring

def keys (r : ℕ) := Icc (-257*(r:ℤ)) (257*(r:ℤ))
def code (B : ℝ) (r : ℕ) (t : ℝ) := round (t/mesh B r)
theorem codes {r : ℕ} (hr : 1 ≤ r) (hb : 0 < B) (hu : pivot z < 2*B) :
    code B r z.re ∈ keys r ∧ code B r z.im ∈ keys r := by
  have he (t : ℝ) (h : |t| < 2*B) : code B r t ∈ keys r := by
    have hh := abs_le.mp (addressBound hb (show (1:ℝ) ≤ r by exact_mod_cast hr) h)
    rw [keys,mem_Icc,code]
    constructor
    · exact_mod_cast (show -257*(r:ℝ) ≤ round (t/mesh B r) by linarith [hh.1])
    · exact_mod_cast hh.2
  unfold pivot at hu
  simp only [max_lt_iff] at hu
  exact ⟨he _ hu.2.1,he _ hu.2.2⟩

theorem countSlots (r K : ℕ) (hr : 1 ≤ r) :
    (keys r).card ^ 2 * (K+1) ≤ 515^2 * r^2 * (K+1) := by
  rw [keys,Int.card_Icc,← mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

end Rectangles.Analysis.Line
