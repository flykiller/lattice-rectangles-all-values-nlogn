import SharedPower
noncomputable section
namespace Rectangles.Analysis.Line
set_option maxRecDepth 8192
open Far Safe Finset Polynomial
open scoped Classical
variable {N : ℕ} {R : ℝ} {a z x : ℂ}

def truncZ (R : ℝ) := (1/(2*R))^94
def invZ (d : ℕ) (a z : ℂ) := (a^d)⁻¹*(inversePoly d).eval z

theorem tailBound (hr : 1 ≤ R) (hz : ‖z‖^6 ≤ 1/(64*R)) (d : ℕ) :
    ‖(-z)^(6*94) * poleRemainder (6*94) d z‖ ≤ truncZ R :=
  poleTail hr hz 94 d

theorem invIdentity (d : ℕ) (hd : d=1 ∨ d=2) (he : x = a*(z+1)) (hx : x ≠ 0) :
    invZ d a z - (x^d)⁻¹ = -((-z)^(6*94) * poleRemainder (6*94) d z) * (x^d)⁻¹ := by
  have ha : a ≠ 0 := left_ne_zero_of_mul (he ▸ hx : a*(z+1) ≠ 0)
  apply mul_right_cancel₀ (pow_ne_zero d hx)
  rw [sub_mul,mul_assoc,inv_mul_cancel₀ (pow_ne_zero d hx),mul_one,invZ,he,mul_pow]
  rw [mul_mul_mul_comm,inv_mul_cancel₀ (pow_ne_zero d ha),one_mul,inversePolyEq d hd,
    sub_right_comm,sub_self,zero_sub]

theorem invErrorOne (hr : 1 ≤ R) (hz : ‖z‖^6 ≤ 1/(64*R))
    (he : x = a*(z+1)) (hx : 1/(N:ℝ) ≤ ‖x‖) (hn : 0 < (N:ℝ)) :
    ‖invZ 1 a z - x⁻¹‖ ≤ truncZ R * N := by
  have hp : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx
  have hi := invIdentity 1 (Or.inl rfl) he (norm_pos_iff.mp hp)
  rw [pow_one] at hi
  rw [hi,norm_mul,norm_neg,norm_inv]
  rw [one_div] at hx
  exact mul_le_mul (tailBound hr hz 1) ((inv_le_comm₀ hp hn).mpr hx) (by positivity)
    ((norm_nonneg _).trans (tailBound hr hz 1))

theorem invErrorTwo (hr : 1 ≤ R) (hz : ‖z‖^6 ≤ 1/(64*R))
    (he : x = a*(z+1)) (hx : 1/(N:ℝ) ≤ ‖x‖) (hn : 0 < (N:ℝ)) :
    ‖invZ 2 a z - (x^2)⁻¹‖ ≤ truncZ R * (N:ℝ)^2 := by
  have hp : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx
  rw [invIdentity 2 (Or.inr rfl) he (norm_pos_iff.mp hp),norm_mul,norm_neg,norm_inv,norm_pow,← inv_pow]
  rw [one_div] at hx
  exact mul_le_mul (tailBound hr hz 2) (pow_le_pow_left₀ (by positivity) ((inv_le_comm₀ hp hn).mpr hx) 2)
    (by positivity) ((norm_nonneg _).trans (tailBound hr hz 2))

def approxZ (w : Bool) (R : ℝ) (a z x : ℂ) :=
  smooth w 0 * invZ 2 a z + deriv (smooth w) 0 * invZ 1 a z + (regular w R).eval x

attribute [local irreducible] invZ inversePoly poleSeries

set_option maxHeartbeats 850000 in
theorem approxBound (w : Bool) (hr : 1 ≤ R) (hz : ‖z‖^6 ≤ 1/(64*R))
    (he : x = a*(z+1)) (hx : 1/(N:ℝ) ≤ ‖x‖) (hn : 1 ≤ (N:ℝ))
    (hu : ‖x‖ ≤ 1/(16*R)) :
    ‖approxZ w R a z x - kernel w x‖ ≤ 384*(N:ℝ)^2 * truncZ R := by
  have hn' : 0 < (N:ℝ) := by linarith
  have hp : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx
  rw [approxZ,restore w (norm_pos_iff.mp hp),add_sub_add_comm,add_sub_add_comm,← mul_sub,← mul_sub]
  have h1 := mul_le_mul (derivBound w) (invErrorOne hr hz he hx hn') (norm_nonneg _) (by norm_num)
  have h2 := mul_le_mul (smoothBound w (x:=0) (by norm_num)) (invErrorTwo hr hz he hx hn') (norm_nonneg _) (by norm_num)
  rw [← norm_mul] at h1 h2
  refine (norm_add_le_of_le (norm_add_le_of_le h2 h1) (regularError hr w hu)).trans ?_
  have ht : 0 ≤ truncZ R := by
    have := lt_of_lt_of_le zero_lt_one hr
    unfold truncZ
    positivity
  change _ + 192*truncZ R ≤ _
  linarith only [mul_le_mul_of_nonneg_right (show 8*(N:ℝ)^2 + 16*N + 192 ≤ 384*(N:ℝ)^2 by nlinarith) ht]

theorem approxBudget (hN : 2 ≤ N) (s : ℕ) :
    384*(N:ℝ)^2 * truncZ (growthR N) ≤ tolerance N s / N.sqrt := by
  have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hr' : 0 < growthR N := by unfold growthR; positivity
  have he := sufficient hN s (4*N:ℝ)⁻¹ (by positivity) (by rw [inv_inv]) true
  rw [demand,div_le_iff₀ (tolPos N s)] at he
  have hx : capF true (4*N:ℝ)⁻¹ = 192*(N:ℝ)^2 := by
    change 12 / ((4*N:ℝ)⁻¹)^2 = _
    rw [inv_pow,div_inv_eq_mul]; ring
  rw [hx] at he
  rw [truncZ,one_div,inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  exact le_trans (le_of_eq (by ring : 384*(N:ℝ)^2*N.sqrt = 2*N.sqrt*(192*(N:ℝ)^2)))
    (he.trans_eq (mul_comm _ _))
end Rectangles.Analysis.Line
