import RoundGrid
noncomputable section
namespace Rectangles.Analysis.Line.Words
open Far Safe Fixed Finset
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
variable {N b c d : ℕ} {u v : ℂ}

def exactAt (b : ℕ) (u : ℂ) := ∃ x, unpack b x = u
def holds (b : ℕ) (u : ℂ) := exactAt b u ∧ ‖u‖ ≤ 2^b
theorem grow (h : b ≤ c) : (2:ℝ)^b ≤ 2^c := pow_le_pow_right₀ (by norm_num) h
theorem liftGrid (h : exactAt b u) (hb : b ≤ c) : exactAt c u := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨x,rfl⟩ := h
  refine ⟨(x.1*2^k,x.2*2^k),?_⟩
  apply Complex.ext <;> simp [unpack,pow_add] <;> field_simp

theorem widen (h : holds b u) (hb : b ≤ c) : holds c u :=
  ⟨liftGrid h.1 hb,h.2.trans (grow hb)⟩
theorem zero (b : ℕ) : holds b 0 :=
  ⟨⟨0,unpackZero _⟩,by simp⟩
theorem one : holds 0 1 :=
  ⟨⟨(1,0),by apply Complex.ext <;> simp [unpack]⟩,by simp⟩
theorem int (x : ℤ) (hx : |(x:ℝ)| ≤ 2^b) : holds b x := by
  refine ⟨liftGrid (b:=0) ⟨(x,0),by apply Complex.ext <;> simp [unpack]⟩ (Nat.zero_le _),?_⟩
  simpa using hx

theorem plusGrid (hu : exactAt b u) (hv : exactAt b v) : exactAt b (u+v) := by
  obtain ⟨x,rfl⟩ := hu
  obtain ⟨y,rfl⟩ := hv
  exact ⟨x+y,unpackAdd _ _ _⟩
theorem plus (hu : holds b u) (hv : holds b v) : holds (b+1) (u+v) := by
  refine ⟨liftGrid (plusGrid hu.1 hv.1) (Nat.le_succ _), (norm_add_le _ _).trans ?_⟩
  exact (add_le_add hu.2 hv.2).trans_eq (by rw [pow_succ]; ring)
theorem mul (hu : holds b u) (hv : holds c v) : holds (b+c) (u*v) := by
  refine ⟨?_,by rw [norm_mul,pow_add]; exact mul_le_mul hu.2 hv.2 (norm_nonneg _) (by positivity)⟩
  obtain ⟨x,rfl⟩ := hu.1
  obtain ⟨y,rfl⟩ := hv.1
  exact ⟨times x y,timesEq _ _ _ _⟩
theorem power (hu : holds b u) (k : ℕ) : holds (b*k) (u^k) := by
  induction k with
  | zero => rw [pow_zero,mul_zero]; exact one
  | succ k ih => rw [pow_succ,Nat.mul_succ]; exact mul ih hu

theorem exactEncode (h : exactAt b u) : unpack b (encode b u) = u := by
  obtain ⟨x,rfl⟩ := h
  simp [encode,unpack,div_mul_cancel₀ _ (by positivity : (2:ℝ)^b ≠ 0)]

theorem signed (h : holds b u) : fits (2*b+2) (encode b u) := by
  let v := encode b u
  have he : ‖unpack b v‖ ≤ 2^b := by rw [show unpack b v = u from exactEncode h.1]; exact h.2
  have aux (a : ℤ) (ha : |(a:ℝ) / 2^b| ≤ ‖unpack b v‖) : |a| < (2:ℤ)^(2*b+2-1) := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^b)] at ha
    have hu := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^b)).mp (ha.trans he)
    rw [← pow_add] at hu
    exact_mod_cast hu.trans_lt
      (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (by omega : b+b < 2*b+2-1))
  exact ⟨aux _ (Complex.abs_re_le_norm (unpack b v)),aux _ (Complex.abs_im_le_norm (unpack b v))⟩

def scaleBits (N : ℕ) := (precision N+9)/10
def frac (N g : ℕ) := (1+scaleBits N)*Nodal.orders + g

theorem bitsCap {M : ℝ} (hm : M ≤ 2^b) :
    Nodal.needBits (growthR N) M ≤ frac N b := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  apply Nat.ceil_le.mpr
  push_cast
  exact (mul_le_mul_of_nonneg_left hm (by unfold growthR; positivity)).trans_eq (by
    unfold frac scaleBits growthR; rw [pow_add (2:ℝ) _ b,pow_mul,pow_add (2:ℝ) 1,pow_one])

theorem recCap {G : ℝ} (hg : G ≤ 2^c) (hu : ‖u‖ ≤ 2^b) (hi : ‖u⁻¹‖ ≤ 2^b) :
    holds (frac N c+b+1) (Nodal.reciprocal (growthR N) G u) := by
  let a := Nodal.needBits (growthR N) (G*‖u‖)
  have he : a ≤ frac N (c+b) := bitsCap (by rw [pow_add]; exact mul_le_mul hg hu (norm_nonneg _) (by positivity))
  have hs : ‖quant a u⁻¹ - u⁻¹‖ ≤ 1 := (quantBound _ _).trans (stepSmall _)
  refine ⟨liftGrid (b:=a) ⟨encode a u⁻¹,rfl⟩ (by unfold frac at *; omega),?_⟩
  have ht := norm_sub_norm_le (quant a u⁻¹) u⁻¹
  have hb : (1:ℝ) ≤ 2^b := one_le_pow₀ (by norm_num)
  refine le_trans (b:=(2:ℝ)^(b+1)) ?_ (grow (by omega))
  change ‖quant a u⁻¹‖ ≤ _
  rw [pow_succ]
  linarith

theorem logCap (x : ℝ) : x ≤ 2^Nat.clog 2 ⌈x⌉₊ :=
  (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) _)

end Rectangles.Analysis.Line.Words
