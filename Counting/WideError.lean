import WideScan

noncomputable section
namespace Rectangles.Analysis.Spread.TwoPass
open Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {t m i B : ℕ} {k a d p : ℤ} {y : ℝ}

def envelope (m i : ℕ) := ∏ j ∈ range i, (m:ℝ)/(↑(j+1:ℕ):ℝ)

theorem envelopeLower (hi : i ≤ m) : 1 ≤ envelope m i := by
  unfold envelope
  rw [← Finset.prod_const_one (s := range i)]
  apply prod_le_prod₀ (fun _ _ => zero_le_one)
  intro j hj
  have h : j+1 ≤ m := by have := mem_range.mp hj; omega
  exact (one_le_div (by positivity : 0 < (↑(j+1:ℕ):ℝ))).mpr (by exact_mod_cast h)

theorem envelopeUpper (m i : ℕ) : envelope m i ≤ 2^(2*m) := by
  rw [envelope,prod_div_distrib,prod_const,card_range,← Nat.cast_prod,
    prod_range_add_one_eq_factorial]
  refine (Real.pow_div_factorial_le_exp _ (by positivity) _).trans ?_
  rw [show (m:ℝ) = (m:ℝ)*1 by ring,Real.exp_nat_mul,pow_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _

theorem stepError (B i : ℕ) (z a : ℤ) (hd : 0 < d) :
    |value B (advance a d i z) - value B z * ((a / (d:ℝ) - i)/(↑(i+1:ℕ):ℝ))| ≤
      stepSize B := by
  let u := z*(a-i*d)
  let v : ℤ := (i+1:ℕ)*d
  have h := Seeds.floorDigit u v (by unfold v; positivity)
  have he : value B z * ((a / (d:ℝ) - i)/(↑(i+1:ℕ):ℝ)) =
      ((u:ℝ)/v)/2^B := by
    unfold value u v
    push_cast
    field_simp
  rw [he,value,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^B),stepSize,← one_div]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem passInvariant (B : ℕ) (hd : 0 < d) (hy : (a:ℝ)/d = y)
    (h0 : 0 ≤ y) (h1 : y ≤ m) (hi : i ≤ m) :
    |falling y i| ≤ envelope m i ∧
    |value B (digitsAt B a d i) - falling y i| ≤ i * envelope m i * stepSize B := by
  induction i with
  | zero => simp [falling,envelope,value,digitsAt]
  | succ i ih =>
    obtain ⟨hl,he⟩ := ih (by omega)
    let f := (y-i)/(↑(i+1:ℕ):ℝ)
    let g := (m:ℝ)/(↑(i+1:ℕ):ℝ)
    have hf : |f| ≤ g := by
      unfold f g
      rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < (↑(i+1:ℕ):ℝ))]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hu : (i:ℝ) ≤ m := by exact_mod_cast (show i ≤ m by omega)
      rw [abs_le]
      constructor <;> linarith
    have eq : falling y (i+1) = falling y i * f := prod_range_succ _ _
    have eg : envelope m (i+1) = envelope m i * g := prod_range_succ _ _
    have hp := envelopeLower hi
    have hs := stepError B i (digitsAt B a d i) a hd
    rw [hy] at hs
    rw [eq,eg]
    constructor
    · rw [abs_mul]
      exact mul_le_mul hl hf (abs_nonneg _) ((abs_nonneg _).trans hl)
    · rw [digitsAt]
      refine (abs_sub_le _ (value B (digitsAt B a d i)*f) _).trans ?_
      rw [← sub_mul,abs_mul]
      have h := mul_le_mul he hf (abs_nonneg _) ((abs_nonneg _).trans he)
      have hu := mul_le_mul_of_nonneg_right hp (show 0 ≤ stepSize B by unfold stepSize; positivity)
      rw [eg,one_mul] at hu
      refine (add_le_add hs h).trans ?_
      push_cast
      linarith only [hu]

def cap (m : ℕ) : ℝ := 2^(3*m)

theorem passBounds (B : ℕ) (hd : 0 < d) (hy : (a:ℝ)/d = y)
    (h0 : 0 ≤ y) (h1 : y ≤ m) (hi : i ≤ m) :
    |falling y i| ≤ cap m ∧
    |value B (digitsAt B a d i) - falling y i| ≤ cap m * stepSize B ∧
    |value B (digitsAt B a d i)| ≤ 2 * cap m := by
  obtain ⟨hf,he⟩ := passInvariant B hd hy h0 h1 hi
  have hu := envelopeUpper m i
  have hh : |falling y i| ≤ cap m := (hf.trans hu).trans
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 2*m ≤ 3*m))
  have hm : m < 2^m := Nat.lt_two_pow_self
  have hi' : (i:ℝ) ≤ 2^m := by exact_mod_cast (hi.trans hm.le)
  have hb : (i:ℝ)*envelope m i ≤ cap m := by
    refine (mul_le_mul hi' hu ((abs_nonneg _).trans hf) (by positivity)).trans_eq ?_
    rw [← pow_add,show m+2*m = 3*m by omega,cap]
  have he' := he.trans (mul_le_mul_of_nonneg_right hb (show 0 ≤ stepSize B by unfold stepSize; positivity))
  refine ⟨hh,he',?_⟩
  have hu' : stepSize B ≤ 1 := by
    rw [stepSize,← one_div,div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ (by norm_num)
  have hx := abs_sub_le (value B (digitsAt B a d i)) (falling y i) 0
  rw [sub_zero,sub_zero] at hx
  linarith only [hx,hh,he',mul_le_mul_of_nonneg_left hu' ((abs_nonneg _).trans hh)]

theorem pairError (hk : k ∈ nodes t) (B : ℕ) (hd : 0 < d)
    (hp : 0 ≤ p) (hu : p ≤ d) :
    |value (B+B) (atIndex B t (buildPair B t p d) k) -
      weight (nodes t) atNode ((p:ℝ)/d) k| ≤ 2^(12*t+2) * stepSize B := by
  obtain ⟨_,_⟩ := mem_Icc.mp hk
  let x := (p:ℝ)/d
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1 := (div_le_one (by positivity : 0 < (d:ℝ))).mpr (by exact_mod_cast hu)
  have ht : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hl : (↑(p+(t-1:ℤ)*d):ℝ)/d = x+t-1 := by unfold x; push_cast; field_simp; ring
  have hr : (↑((t:ℤ)*d-p):ℝ)/d = (t:ℝ)-x := by unfold x; push_cast; field_simp
  obtain ⟨hf,he,_⟩ := passBounds (m:=2*t) (i:=(k+t-1).toNat) B hd hl
    (by linarith) (by push_cast; linarith) (by omega)
  obtain ⟨_,hg,hv⟩ := passBounds (m:=2*t) (i:=((t:ℤ)-k).toNat) B hd hr
    (by linarith) (by push_cast; linarith) (by omega)
  rw [readPair hk,splitWeight hk]
  have aux (u v l r : ℝ) (h1 : |u-l| ≤ cap (2*t)*stepSize B)
      (h2 : |v-r| ≤ cap (2*t)*stepSize B) (h3 : |l| ≤ cap (2*t))
      (h4 : |v| ≤ 2*cap (2*t)) :
      |u*v-l*r| ≤ 2^(12*t+2)*stepSize B := by
    rw [show u*v-l*r = (u-l)*v+l*(v-r) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul h1 h4 (abs_nonneg _) ((abs_nonneg _).trans h1))
      (mul_le_mul h3 h2 (abs_nonneg _) ((abs_nonneg _).trans h3))).trans ?_
    have h : 0 ≤ cap (2*t)^2*stepSize B := by unfold stepSize; positivity
    rw [show (2:ℝ)^(12*t+2) = cap (2*t)^2 * 4 by
      unfold cap; rw [← pow_mul,show 12*t+2 = 3*(2*t)*2+2 by omega,pow_add]; norm_num]
    linarith only [h]
  exact aux _ _ _ _ he hg hf hv

end Rectangles.Analysis.Spread.TwoPass
