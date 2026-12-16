import SampleLine
noncomputable section
namespace Rectangles.Analysis.Line.Nodal
set_option maxRecDepth 8192
open scoped Classical
open Far Safe Finset Polynomial
def inversePoly (d : ℕ) : ℂ[X] := poleSeries (6*orders) d

theorem inverseDegree {d : ℕ} (_h : d ≤ 2) : (inversePoly d).natDegree < 6*orders :=
  poleDegree (Nat.mul_pos (by decide : 0 < 6) (Nat.succ_pos steps)) d

theorem inversePolyEq (d : ℕ) (hd : d=1 ∨ d=2) (z : ℂ) :
    (inversePoly d).eval z * (z+1)^d = 1-(-z)^(6*orders) * poleRemainder (6*orders) d z :=
  poleSeriesEval _ _ hd _

open Far Safe Finset Polynomial
open scoped Classical
variable {N : ℕ} {R : ℝ} {a z x : ℂ}

def truncZ (R : ℝ) := (1/(2*R))^orders
def invZ (d : ℕ) (a z : ℂ) := (a^d)⁻¹*(inversePoly d).eval z

theorem tailBound (hr : 1 ≤ R) (hz : ‖z‖^6 ≤ 1/(64*R)) (d : ℕ) :
    ‖(-z)^(6*orders) * poleRemainder (6*orders) d z‖ ≤ truncZ R :=
  poleTail hr hz orders d

theorem invIdentity (d : ℕ) (hd : d=1 ∨ d=2) (he : x = a*(z+1)) (hx : x ≠ 0) :
    invZ d a z - (x^d)⁻¹ = -((-z)^(6*orders) * poleRemainder (6*orders) d z) * (x^d)⁻¹ := by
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
    ‖approxZ w R a z x - kernel w x‖ ≤ 256*(N:ℝ)^2 * truncZ R := by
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
  linarith only [mul_le_mul_of_nonneg_right (show 8*(N:ℝ)^2 + 16*N + 192 ≤ 256*(N:ℝ)^2 by nlinarith) ht]

theorem approxBudget (hfast : 2^32 ≤ N) (s : ℝ) :
    384*(N:ℝ)^2 * truncZ (growthR N) ≤ tolerance N s / N.sqrt := by
  have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hr' : 0 < growthR N := by unfold growthR; positivity
  have he := sufficient hfast s (4*N:ℝ)⁻¹ (by positivity) (by rw [inv_inv]) true
  rw [demand,div_le_iff₀ (tolPos N s)] at he
  have hx : capF true (4*N:ℝ)⁻¹ = 192*(N:ℝ)^2 := by
    change 12 / ((4*N:ℝ)⁻¹)^2 = _
    rw [inv_pow,div_inv_eq_mul]; ring
  rw [hx] at he
  rw [truncZ,one_div,inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  exact le_trans (le_of_eq (by ring : 384*(N:ℝ)^2*N.sqrt = 2*N.sqrt*(192*(N:ℝ)^2)))
    (he.trans_eq (mul_comm _ _))

set_option maxHeartbeats 800000
def mass (P : ℂ[X]) (q : ℕ) := ∑ k ∈ range q, ‖P.coeff k‖
def factor (R : ℝ) (P : ℂ[X]) (q d k : ℕ) (u : ℂ) :=
  reciprocal R (mass P q + 1) (u^(d+k))

def roundedEval (R : ℝ) (P : ℂ[X]) (q d : ℕ) (h u t : ℂ) :=
  (h^d)⁻¹ * ∑ k ∈ range q, P.coeff k * (factor R P q d k u * t^k)

theorem powerFactor (d k : ℕ) (h u t : ℂ) :
    (h^d)⁻¹ * ((u^(d+k))⁻¹ * t^k) = ((h*u)^d)⁻¹ * (t/u)^k := by
  rw [pow_add,mul_pow,div_pow,mul_inv,mul_inv,div_eq_mul_inv]
  ring

theorem polyPerturb (hr : 1 ≤ R) {P : ℂ[X]} {q : ℕ} (hq : P.natDegree < q)
    (d : ℕ) (h u t : ℂ) (ht : ‖t/u‖ ≤ 1) :
    ‖roundedEval R P q d h u t - ((h*u)^d)⁻¹*P.eval (t/u)‖ ≤ rate R * ‖((h*u)^d)⁻¹‖ := by
  have hm : 0 ≤ mass P q := by unfold mass; positivity
  have hp : 0 < R := by linarith
  let G := mass P q + 1
  let δ := rate R/G
  have hg : 0 < G := by unfold G; positivity
  have hd : 0 ≤ δ := by unfold δ rate; positivity
  rw [roundedEval,eval_eq_sum_range' hq,mul_sum,mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (g:=fun k => ‖P.coeff k‖*(δ*‖((h*u)^d)⁻¹‖)) ?_).trans ?_)
  · intro k _
    let a := (h^d)⁻¹
    let b := factor R P q d k u
    let c := (u^(d+k))⁻¹
    have he : a*(P.coeff k*(b*t^k)) - ((h*u)^d)⁻¹*(P.coeff k*(t/u)^k) =
        P.coeff k*(a*((b-c)*t^k)) := by
      unfold a c
      rw [mul_left_comm ((h*u)^d)⁻¹,← powerFactor]; ring
    rw [he,norm_mul,norm_mul,norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hh : ‖b-c‖ ≤ δ*‖c‖ := relativeError hr hg _
    calc
      _ ≤ ‖a‖ * (δ*‖c‖ * ‖t^k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (norm_nonneg _)) (norm_nonneg _)
      _ = δ*‖a*(c*t^k)‖ := by rw [norm_mul,norm_mul]; ring
      _ ≤ _ := by
        unfold a c
        rw [powerFactor,norm_mul,norm_pow (t/u)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)) hd
  · rw [← sum_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (show mass P q ≤ G by unfold G; linarith) hd).trans_eq
        (mul_div_cancel₀ _ hg.ne')) (norm_nonneg _)

theorem invBase {h u t : ℂ} (hr : 1 ≤ R) (hz : ‖t/u‖^6 ≤ 1/(64*R))
    (he : x = h*u*(t/u+1)) (hx : 1/(N:ℝ) ≤ ‖x‖) (hn : 1 ≤ (N:ℝ)) :
    ‖t/u‖ ≤ 1 ∧ ‖(h*u)⁻¹‖ ≤ 2*N := by
  have hn' : 0 < (N:ℝ) := by linarith
  have hp : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx
  have ht : ‖t/u‖ ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 1)
    rw [one_pow]
    exact hz.trans ((div_le_iff₀ (by linarith : 0 < 64*R)).mpr (by linarith))
  have hs : t/u+1 ≠ 0 := right_ne_zero_of_mul (he ▸ norm_pos_iff.mp hp : h*u*(t/u+1) ≠ 0)
  have hc : (h*u)⁻¹ = (t/u+1)*x⁻¹ := by
    rw [he,mul_inv (h*u) (t/u+1),mul_left_comm,mul_inv_cancel₀ hs,mul_one]
  rw [hc,norm_mul]
  rw [one_div] at hx
  exact ⟨ht,mul_le_mul ((norm_add_le _ _).trans (by rw [norm_one]; linarith))
    (by rw [norm_inv]; exact (inv_le_comm₀ hp hn').mpr hx) (norm_nonneg _) (by norm_num)⟩

end Rectangles.Analysis.Line.Nodal
