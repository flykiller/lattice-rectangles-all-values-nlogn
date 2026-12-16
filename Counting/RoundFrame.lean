import RoundWidth
import BuildFields
noncomputable section
namespace Rectangles.Analysis.Line.Words
open Far Safe Fixed Finset
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
variable {N a b : ℕ} {i k : VecZ} {z : Build.Shape} {key : Build.Key}

def digits (N : ℕ) := 12+2*scaleBits N+precision N/60
def base (N : ℕ) := 64+5*precision N
def boxGrid (z : Build.Shape) := gridBox (2^z.1) (2^z.2)

theorem stepEq (N : ℕ) : stepZ N = 1/(2:ℝ)^digits N := by
  unfold stepZ reserveZ growthR fineZ digits scaleBits
  push_cast
  rw [pow_add (2:ℝ) (12+_),pow_add (2:ℝ) 12,mul_comm 2 ((precision N+9)/10),pow_mul]
  field_simp
  ring

theorem rawCap {m : ℕ} {x : ℤ} (h : x ∈ axisZ m) (hm : m ≤ 2^a) : |(x:ℝ)| ≤ 2^a := by
  have hh : |x| ≤ (m:ℤ) := abs_le.mpr (mem_Icc.mp h)
  exact_mod_cast (hh.trans (by exact_mod_cast hm : (m:ℤ) ≤ 2^a))

theorem inputCap (hk : k ∈ alphabetZ N globalCap) : holds (base N) (unpackZ N k) := by
  have hm : wideZ globalCap ≤ 2^25 := by decide
  have hx : wideRealZ ≤ 2^18 := by decide
  have hf : fineZ N ≤ 2^precision N := Nat.pow_le_pow_right (by decide)
    (show precision N/60 ≤ precision N by omega)
  have hr : rad N ≤ 2^precision N := Nat.pow_le_pow_right (by decide)
    (show (precision N+9)/10 ≤ precision N by omega)
  have hp : precision N+1 ≤ 2^precision N := Nat.lt_two_pow_self
  have h1 : wideRealZ * rad N^2 * fineZ N ≤ 2^(base N-1) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul hx (Nat.pow_le_pow_left hr 2)) hf).trans ?_
    rw [← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold base; omega)
  have h2 : wideZ globalCap * (precision N+1) * fineZ N ≤ 2^(base N-1) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul hm hp) hf).trans ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold base; omega)
  have he : unpackZ N k = unpack (digits N) k := by
    apply Complex.ext <;> simp [unpackZ,unpack,stepEq,div_eq_mul_inv]
  refine ⟨liftGrid (b:=digits N) ⟨k,he.symm⟩ (by unfold digits base scaleBits; omega),
    (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  have hs : stepZ N ≤ 1 := by rw [stepEq,div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  simp only [unpackZ,abs_mul,abs_of_pos (stepPos N)]
  refine (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hs).trans
    (rawCap (mem_product.mp hk).1 h1)) ((mul_le_of_le_one_right (abs_nonneg _) hs).trans
    (rawCap (mem_product.mp hk).2 h2))).trans_eq ?_
  rw [← mul_two,← pow_succ,Nat.sub_add_cancel (by unfold base; omega)]

theorem coordBits {x : ℤ} (h : x ∈ Icc (0:ℤ) (2^a)) (ha : a ≤ b) :
    holds b x ∧ holds b (((x:ℝ)/(2^a:ℕ):ℝ):ℂ) := by
  obtain ⟨h0,h1⟩ := mem_Icc.mp h
  have hu : |(x:ℝ)| ≤ 2^a := by rw [abs_of_nonneg (by exact_mod_cast h0)]; exact_mod_cast h1
  refine ⟨int _ (hu.trans (grow ha)),widen (b:=a) ⟨⟨(x,0),?_⟩,?_⟩ ha⟩
  · apply Complex.ext <;> simp only [unpack,Complex.ofReal_re,Complex.ofReal_im,Int.cast_zero,zero_div,Nat.cast_pow,Nat.cast_ofNat]
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_div]
    push_cast
    rw [abs_of_pos (by positivity : 0 < (2:ℝ)^a)]
    exact ((div_le_one (by positivity)).mpr hu).trans (one_le_pow₀ (by norm_num))

theorem frameCap (hz : z ∈ shapeCodes N) (hk : key ∈ keysZ N globalCap) (hi : i ∈ boxGrid z)
    (r : Fin 3) :
    let F := Build.frame N z key
    holds (base N) (axesZ r i) ∧ holds (base N) (F.u i) ∧ holds (base N) (F.v i) ∧
    holds (2*base N+2) (F.w i) ∧ (F.keep i → ‖(F.w i)⁻¹‖ ≤ 2^(2*base N+2)) := by
  intro F
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hz).1
  have ha : z.1 ≤ base N := by have := mem_range.mp hx; unfold dimCount at this; unfold base; omega
  have hb : z.2 ≤ base N := by have := mem_range.mp hy; unfold dimCount at this; unfold base; omega
  obtain ⟨h1,h2⟩ := mem_product.mp hi
  obtain ⟨h3,h4⟩ := coordBits (x:=i.1) (by simpa using h1) ha
  obtain ⟨h5,h6⟩ := coordBits (x:=i.2) (by simpa using h2) hb
  have h7 := widen one (Nat.zero_le (base N))
  refine ⟨?_,h7,h6,?_,?_⟩
  · fin_cases r
    · exact h7
    · exact h3
    · exact h5
  · have hs := plus (mul (inputCap (mem_product.mp hk).1) h7)
      (mul (inputCap (mem_product.mp hk).2) h6)
    exact widen (plus hs (widen h4 (by omega))) (by omega)
  · intro h
    have hh : reserveZ N < |(F.w i).re| := h
    have hp := hh.trans_le (Complex.abs_re_le_norm _)
    rw [norm_inv]
    refine (inv_anti₀ (reservePos N) hp.le).trans ?_
    rw [reserveZ,one_div,inv_inv,growthR,← pow_mul,show (512:ℝ) = 2^9 by norm_num,← pow_add]
    exact grow (by unfold base; omega)

end Rectangles.Analysis.Line.Words
