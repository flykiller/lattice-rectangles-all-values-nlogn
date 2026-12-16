import LineRowOrder
import NodeSchedule
import OrderBudget
noncomputable section
namespace Rectangles.Analysis.Line.Nodal
open Far Safe Real Finset
open scoped Classical
variable {N : ℕ}
attribute [local irreducible] matrixBits
set_option maxRecDepth 8192

-- Unit-circle interpolation makes each coefficient an average of unit rotations.
def fixed (i : Fin orders) := root orders ^ i.val
private theorem positiveOrder (m : ℕ) : stepsFor m + 1 ≠ 0 := Nat.succ_ne_zero _
private theorem rootPrimitive (k : ℕ) (hk : k ≠ 0) : IsPrimitiveRoot (root k) k :=
  Complex.isPrimitiveRoot_exp _ hk

theorem primitive : IsPrimitiveRoot (root orders) orders :=
  rootPrimitive orders (positiveOrder matrixBits)
theorem distinct : Function.Injective fixed :=
  fun i j h => Fin.ext (primitive.pow_inj i.isLt j.isLt h)
theorem onCircle (i : Fin orders) : ‖fixed i‖ = 1 := by
  rw [fixed,norm_pow,primitive.norm'_eq_one (positiveOrder matrixBits),one_pow]
theorem inside (i : Fin orders) : ‖fixed i‖ ≤ 1 := (onCircle i).le

def budgetCell (D H : ℝ) (w : Bool) := 2*(4/D)^orders * capF w H
def tolerance (N : ℕ) (_s : ℝ) := stepSize (nodeBits N+1)
def demand (N : ℕ) (s H : ℝ) (w : Bool) := 2*N.sqrt*capF w H/tolerance N s
theorem tolPos (N : ℕ) (s : ℝ) : 0 < tolerance N s := by unfold tolerance stepSize; positivity

theorem sufficient (hn : 2^32 ≤ N) (s H : ℝ) (hp : 0 < H)
    (hc : H⁻¹ ≤ 4*N) (w : Bool) :
    demand N s H w ≤ (2*growthR N)^orders := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have he : (N:ℝ) ≤ (2:ℝ)^precision N := by exact_mod_cast precisionBound N
  have hk : (N.sqrt:ℝ) ≤ (2:ℝ)^((precision N+1)/2) := by
    have hu : N.sqrt ≤ 2^((precision N+1)/2) := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      rw [← pow_mul]
      exact (Nat.sqrt_le' N).trans ((precisionBound N).trans
        (Nat.pow_le_pow_right (by decide) (by omega)))
    exact_mod_cast hu
  have ha : capF w H ≤ 192*(N:ℝ)^2 := by
    cases w
    · change 4/H ≤ _
      rw [div_eq_mul_inv]; nlinarith
    · change 12/H^2 ≤ _
      rw [div_eq_mul_inv,← inv_pow]
      nlinarith [pow_le_pow_left₀ (by positivity) hc 2]
  have hb : 2*(N.sqrt:ℝ)*capF w H ≤
      (2:ℝ)^9*2^((precision N+1)/2)*((2:ℝ)^precision N)^2 := by
    have hq : 0 ≤ capF w H := by unfold capF; split <;> positivity
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 2))
      (ha.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2)
      (by norm_num : (0:ℝ) ≤ 192))) hq (by positivity)
    linarith only [hh,show (0:ℝ) ≤ 2^((precision N+1)/2)*((2:ℝ)^precision N)^2 by positivity]
  rw [demand,tolerance,stepSize,div_inv_eq_mul,growthR,← pow_succ',← pow_mul]
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
  rw [← pow_mul,← pow_add,← pow_add,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have hp' : 33 ≤ precision N := by
    have h : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide : 1 < 2) _
    by_contra! h'
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : precision N ≤ 32)
    omega
  have hc' := orderBudget (precision N) (workBits N) matrixBits hp' (workSharp N)
  unfold orders steps nodeBits coeffBits
  omega

variable {H q g D : ℝ} {z : ℂ}
theorem farBound (h : Sep H q g D) (y : ℝ) (w : Bool) (hd : 2 ≤ D) (hz : ‖z‖ ≤ 1) :
    ‖(Lagrange.interpolate Finset.univ fixed (term w q g y ∘ fixed)).eval z - term w q g y z‖ ≤
      2*(4/D)^orders * capF w H := by
  have hp := h.pos
  have hc : 0 ≤ capF w H := by unfold capF; split <;> positivity
  have hd' : 0 < D-1 := by linarith
  have hd0 : 0 < D := by linarith
  have hb : 2/(D-1) ≤ 4/D := by rw [div_le_div_iff₀ hd' hd0]; linarith
  have he : D/(D-1) ≤ 2 := by rw [div_le_iff₀ hd']; linarith
  refine (cellError h y w (by linarith) distinct inside hz).trans ?_
  calc
    _ = D/(D-1) * (2/(D-1))^orders * capF w H := by rw [div_eq_mul_inv D]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul he (pow_le_pow_left₀ (by positivity) hb _) (by positivity) (by norm_num)) hc

end Rectangles.Analysis.Line.Nodal
