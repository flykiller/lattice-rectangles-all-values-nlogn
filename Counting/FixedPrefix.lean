import BuildCatalogue
noncomputable section
namespace Rectangles.Analysis.Line.Fixed
open Safe Far Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N B n l m : ℕ}

def accumulate (B m : ℕ) (f : ℕ → ℂ) :=
  Build.fill (0:VecZ) (fun i a => encode B (f (i+1)) + a) m

theorem accCost (B m : ℕ) (f : ℕ → ℂ) : (accumulate B m f).cost = m+1 :=
  (Build.fillSpec _ _ _).2

theorem accExact (B : ℕ) (f : ℕ → ℂ) (hn : n ≤ m) :
    (accumulate B m f).out.getD n 0 = ∑ i ∈ Ioc 0 n, encode B (f i) := by
  rw [accumulate,(Build.fillSpec _ _ _).1]
  refine scanEq _ _ (fun t => ∑ i ∈ Ioc 0 t, encode B (f i)) (by simp) ?_ hn
  intro t
  rw [Nodal.stepIoc,sum_insert (by simp)]

theorem accError (B : ℕ) (f : ℕ → ℂ) (hn : n ≤ m) :
    ‖unpack B ((accumulate B m f).out.getD n 0) - ∑ i ∈ Ioc 0 n, f i‖ ≤ n*stepSize B := by
  rw [accExact _ _ hn,unpackSum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => encodeBound B (f i))).trans_eq ?_)
  rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]

def leafBits (N : ℕ) :=
  nodeBits N + Nat.clog 2 (leafM N) + Nat.clog 2 Nodal.orders + 3

theorem leafLinear (hn : 2 ≤ N) :
    leafBits N ≤ 19*precision N + 2*precision N/5 + 119 + matrixBits + Nat.clog 2 Nodal.orders := by
  have hh : Nat.clog 2 N.sqrt ≤ precision N :=
    Nat.clog_mono_right 2 (show N.sqrt ≤ N+2 by have := Nat.sqrt_le_self N; omega)
  have he : Nat.clog 2 (leafM N) = 2*Nat.clog 2 N.sqrt/5 := Nat.clog_pow _ _ (by decide)
  have hu := nodeLinear hn
  unfold leafBits
  omega

theorem budget (N : ℕ) :
    (Nodal.orders:ℝ)*(2*leafM N*stepSize (leafBits N)) ≤ stepSize (nodeBits N+2) := by
  have hk : (leafM N:ℝ) ≤ 2^Nat.clog 2 (leafM N) := by
    exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) (leafM N))
  have ho : (Nodal.orders:ℝ) ≤ 2^Nat.clog 2 Nodal.orders := by
    exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) Nodal.orders)
  have he := mul_le_mul ho hk (by positivity) (by positivity)
  have hp : (0:ℝ) ≤ stepSize (leafBits N) := by unfold stepSize; positivity
  calc
    _ = 2*((Nodal.orders:ℝ)*leafM N)*stepSize (leafBits N) := by ring
    _ ≤ 2*(2^Nat.clog 2 Nodal.orders * 2^Nat.clog 2 (leafM N))*stepSize (leafBits N) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) hp
    _ = _ := by
      unfold stepSize leafBits
      rw [pow_add,pow_add,pow_add,pow_add]
      field_simp

-- Binomial expansion has unit absolute row sum when |x|+|y| ≤ 1.
def blend (x y : ℂ) (d j : ℕ) := x^j*y^(d-j)*(d.choose j:ℂ)

theorem mass (x y : ℂ) (hx : ‖x‖ ≤ 1/2) (hy : ‖y‖ ≤ 1/2) (d : ℕ) :
    ∑ j ∈ range (d+1), ‖blend x y d j‖ ≤ 1 := by
  simp only [blend,norm_mul,norm_pow,Complex.norm_natCast]
  rw [← add_pow]
  exact pow_le_one₀ (by positivity) (by linarith)

theorem weightBound (hn : 2 ≤ N) (p : Bool) :
    ‖(if p then 1/(N.sqrt:ℂ) else 0)‖ ≤ 1 := by
  have hk : (1:ℝ) ≤ N.sqrt := by exact_mod_cast Nat.sqrt_pos.mpr (by omega : 0 < N)
  split
  · rw [norm_div,norm_one,Complex.norm_natCast]
    exact div_le_one_of_le₀ hk (by positivity)
  · simp
end Rectangles.Analysis.Line.Fixed
