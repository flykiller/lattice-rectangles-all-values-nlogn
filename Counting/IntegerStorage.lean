import IntegerWidths
noncomputable section
namespace Rectangles.Analysis.Line.ZTransform
open Fixed Safe Far
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {N M i R : ℕ} {u : Data}

theorem stepLimit (hi : i ≤ grid M) : 3*i*stepSize (high M) ≤ 1 := by
  rw [stepSize,← div_eq_mul_inv,div_le_one (by positivity)]
  have he : (i:ℝ) ≤ 2^Safe.levels M := by exact_mod_cast hi
  refine le_trans (b:=(2:ℝ)^(Safe.levels M+2)) ?_ (Words.grow (by unfold high extra; omega))
  rw [pow_add]
  linarith [show (0:ℝ) ≤ i by positivity]

theorem termFits {v r : VecZ} {a z : ℂ} (ha : ‖a‖ ≤ 1) (hz : 1 ≤ ‖z‖)
    (hv : unpack (high M) v = a) (hr : ‖unpack (high M) r - z‖ ≤ stepSize (high M))
    (hi : i ≤ grid M) (hu : ‖z‖^i ≤ 2^(2*Safe.places M)) :
    fits (width M) (term i (high M) v r) := by
  have he := drift hv ha hz hr (stepLimit hi)
  have he' := he.trans (mul_le_of_le_one_left (by positivity) (stepLimit hi))
  have h := norm_add_le (unpack (high M) (term i (high M) v r)-a*z^i) (a*z^i)
  rw [sub_add_cancel,norm_mul,norm_pow] at h
  apply signedCap (B:=high M) (c:=2*Safe.places M+1) _ (by unfold width high extra; omega)
  rw [pow_succ,mul_two]
  exact h.trans (add_le_add (he'.trans hu) ((mul_le_of_le_one_left (by positivity) ha).trans hu))

def powersFit (N M : ℕ) (u : Data) :=
  fits (width M) u.rotation ∧ fits (width M) u.radial ∧
  (∀ i ≤ grid M, fits (width M) (term i (high M) (2^high M,0) u.rotation)) ∧
  (∀ i ≤ N+1, fits (width M)
    (term i (high M) (2^(high M-Safe.levels M),0) u.radial))

theorem progressionsSafe (hM : 2 ≤ M) (hm : N ≤ M) (h : ready N M u) :
    powersFit N M u := by
  have hg := (gridBounds _ hM).1
  have h0 : 0 < grid M := by omega
  have hr : ‖radix M‖ = 1 := by
    rw [radix,norm_inv,(Poles.primitiveRoot h0).norm'_eq_one h0.ne',inv_one]
  have h1 := growthCap hM (show 1 ≤ M by omega)
  rw [pow_one] at h1
  have aux (x : VecZ) (z : ℂ) (hx : ‖unpack (high M) x - z‖ ≤ stepSize (high M))
      (hz : ‖z‖ ≤ 2^Safe.places M) : fits (width M) x := by
    have e := norm_add_le (unpack (high M) x - z) z
    rw [sub_add_cancel] at e
    apply signedCap (B:=high M) (c:=Safe.places M+1) _ (by unfold width high extra; omega)
    rw [pow_succ]
    linarith only [e,hx,hz,stepSmall (high M),one_le_pow₀ (n:=Safe.places M) (by norm_num : (1:ℝ) ≤ 2)]
  refine ⟨aux _ _ h.1 (by rw [hr]; exact one_le_pow₀ (by norm_num)),aux _ _ h.2.1 h1.2,
    fun j hj => ?_,fun j hj => ?_⟩
  · exact termFits (by simp) hr.ge (phaseSeed M) h.1 hj
      (by rw [hr,one_pow]; exact one_le_pow₀ (by norm_num))
  · have hs : ‖(grid M:ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv,Complex.norm_natCast]; exact inv_le_one_of_one_le₀ (by exact_mod_cast h0)
    refine termFits hs h1.1 (scaleSeed M) h.2.1 (by omega) ?_
    have he := (growthCap hM (le_refl M)).2
    rw [two_mul,pow_add]
    refine le_trans (pow_le_pow_right₀ h1.1 (by omega : j ≤ M+M)) ?_
    rw [pow_add]
    exact mul_self_le_mul_self (by positivity) he

-- Scalar temporaries in a complex multiply-add and subsequent nearest division.
-- The denominator Q is D or D². This also covers a pure product by taking a = 0.
theorem temporary {D Q a b c e f : ℤ}
    (hd : |D| ≤ 2^R) (hq : |Q| ≤ 2^(2*R))
    (ha : |a| ≤ 2^R) (hb : |b| ≤ 2^R) (hc : |c| ≤ 2^R)
    (he : |e| ≤ 2^R) (hf : |f| ≤ 2^R) :
    |2*(D*a+(b*c+e*f))+Q| < 2^(2*R+3) ∧ |2*Q| < 2^(2*R+3) := by
  have aux (x y : ℤ) (hx : |x| ≤ 2^R) (hy : |y| ≤ 2^R) : |x*y| ≤ 2^(2*R) := by
    rw [abs_mul,two_mul,pow_add]
    exact mul_le_mul hx hy (abs_nonneg _) (by positivity)
  have x := abs_le.mp (aux _ _ hd ha)
  have y := abs_le.mp (aux _ _ hb hc)
  have z := abs_le.mp (aux _ _ he hf)
  rw [pow_add,abs_lt,abs_lt]
  rw [abs_le] at hq
  have h : (0:ℤ) < 2^(2*R) := by positivity
  norm_num
  omega

end Rectangles.Analysis.Line.ZTransform
