import FastRootBank
namespace Rectangles.Analysis.Digits.Fast.Radial
open Line Line.Fixed Line.ZTransform Seeds
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b i c k m j a H R W n : ℕ} {w p : Bool}

theorem drift (x : ℕ → ℂ) {u : ℂ} (hu : ‖u‖ ≤ 1)
    (h0 : ‖x 0-u‖ + stepSize (2*steps H) ≤ 2048*stepSize (2*steps H))
    (update : ∀ j, ‖x (j+1) - x j*x j‖ ≤ stepSize (2*steps H))
    (hi : i ≤ steps H) :
    ‖x i-u^(2^i)‖ + stepSize (2*steps H) ≤ allowance (steps H) i := by
  have hd : 0 ≤ stepSize (2*steps H) := by unfold stepSize; positivity
  induction i with
  | zero => simpa only [allowance,pow_zero,pow_one,one_mul] using h0
  | succ i ih =>
    let z := u^(2^i)
    have h := ih (by omega)
    have hz : ‖z‖ ≤ 1 := by unfold z; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu
    have he : ‖x i-z‖ ≤ 1 := (le_add_of_nonneg_right hd).trans
      (h.trans (allowanceSmall (by omega)))
    have he' : ‖x i*x i-z*z‖ ≤ ‖x i-z‖*3 := (squareError _ _).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hz,he]) (norm_nonneg _))
    rw [show u^(2^(i+1)) = z*z by unfold z; rw [pow_succ 2 i,pow_mul,pow_two]]
    have hc := (norm_sub_le_norm_sub_add_norm_sub _ (x i*x i) _).trans
      (add_le_add (update i) he')
    rw [show allowance (steps H) (i+1) = 3*allowance (steps H) i by
      unfold allowance; rw [pow_succ]; ring]
    change ‖x i-z‖ + _ ≤ _ at h
    linarith only [hc,h,hd]

def first (H a n : ℕ) : VecZ :=
  ((2:ℤ)^(2*steps H)-linearDigit (steps H) (common H) (2*↑a) n,0)
def raw (H a n : ℕ) (j : ℕ) := Seeds.iterate (2^(2*steps H)) (first H a n) j
def value (H a n : ℕ) := Line.ZTransform.shrink (2^(2*steps H-H)) (raw H a n (steps H))

noncomputable def target (a n : ℕ) := -argument false (2*↑a) n
noncomputable def x (H a n j : ℕ) := unpack (2*steps H) (raw H a n j)

theorem initial (H : ℕ) (ha : a < n) :
    ‖x H a n 0-(1+seedArg (target a n) (steps H))‖ ≤ 3*stepSize (2*steps H) := by
  have hc : |2*(a:ℤ)| ≤ 6*(n:ℤ) := by rw [abs_of_nonneg (by positivity)]; omega
  have h := initialError (c:=2*(a:ℤ)) (steps H) false (by omega : 0<n) hc
  rw [← norm_neg] at h
  refine le_trans (le_of_eq (congrArg norm ?_)) h
  have he : x H a n 0 + unpack (2*steps H) (Seeds.initial (steps H)
      (piNum (steps H+10)) false (2*↑a) n) = 2 := by
    change unpack (2*steps H) (first H a n) + _ = _
    apply Complex.ext <;> simp only [first,unpack,Seeds.initial,common,Bool.false_eq_true,
      ite_false,Complex.add_re,Complex.add_im,Int.cast_add,
      Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_zero] <;> norm_num
    field_simp
    ring
  rw [target,seedArg,seedArg,neg_div]
  linear_combination he

theorem error (H : ℕ) (ha : a < n) (hi : i ≤ steps H) :
    ‖x H a n i - Complex.exp (seedArg (target a n) (steps H))^(2^i)‖ +
      stepSize (2*steps H) ≤ allowance (steps H) i ∧ ‖x H a n i‖ ≤ 2 := by
  have hc : |2*(a:ℤ)| ≤ 6*(n:ℤ) := by rw [abs_of_nonneg (by positivity)]; omega
  have hz : ‖target a n‖ ≤ 32 := by rw [target,norm_neg]; exact angleBound false (by omega) hc
  have hu : ‖Complex.exp (seedArg (target a n) (steps H))‖ ≤ 1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff,seedArg,target,neg_div,Complex.neg_re,neg_nonpos]
    rw [div_eq_mul_inv,← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_pow,← Complex.ofReal_inv,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    simp only [argument,Bool.false_eq_true,ite_false]
    positivity
  have upd (j : ℕ) : ‖x H a n (j+1)-x H a n j*x H a n j‖ ≤ stepSize (2*steps H) := by
    have hh : raw H a n (j+1) = Line.ZTransform.shrink (2^(2*steps H))
        (times (raw H a n j) (raw H a n j)) := by simp only [raw,Seeds.iterate,Nat.fold_succ]
    simp only [x,hh]
    rw [shrinkEq (2*steps H) (2*steps H),timesEq]
    exact encodeBound _ _
  have he := drift _ hu (seedStart hz H _ (initial H ha)) upd hi
  refine ⟨he,?_⟩
  have hv := (le_add_of_nonneg_right (show 0 ≤ stepSize (2*steps H) by unfold stepSize; positivity)).trans
    (he.trans (allowanceSmall hi))
  let z := Complex.exp (seedArg (target a n) (steps H))^(2^i)
  have he' : ‖z‖ ≤ 1 := by unfold z; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu
  have ht := norm_add_le (x H a n i - z) z
  rw [sub_add_cancel] at ht
  exact ht.trans ((add_le_add hv he').trans (by norm_num))

theorem correct (H : ℕ) (ha : a < n) :
    ‖unpack H (value H a n) - Complex.exp (target a n)‖ ≤ stepSize H := by
  have e := (error H ha (le_refl (steps H))).1
  have he : Complex.exp (seedArg (target a n) (steps H))^(2^steps H) =
      Complex.exp (target a n) := by
    rw [← Complex.exp_nat_mul,seedArg]
    push_cast
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℂ)^steps H ≠ 0)]
  rw [he] at e
  have h : ‖x H a n (steps H)-Complex.exp (target a n)‖ ≤ stepSize H/4 := by
    have hu := reserve H
    norm_num at hu
    linarith only [e,hu,show 0 ≤ stepSize (2*steps H) by unfold stepSize; positivity,
      show 0 ≤ stepSize H by unfold stepSize; positivity]
  rw [value,shrinkEq H (2*steps H-H),Nat.add_sub_of_le (by unfold steps; omega)]
  exact rounded H h
