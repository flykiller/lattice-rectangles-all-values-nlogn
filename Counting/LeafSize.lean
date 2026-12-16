import LeafCount
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
theorem largeLeafDamping (hN : 2^40 ≤ N) : (2*precision N+69)*rad N^3 ≤ 6*N.sqrt := by
  let d := (precision N+9)/10
  have hp : precision N ≤ 10*d := by unfold d; omega
  have hk : 2^20 ≤ N.sqrt := by by_contra! h; rw [Nat.sqrt_lt] at h; omega
  by_cases h : d ≤ 5
  · have hr : rad N ≤ 32 := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) h
    have := Nat.mul_le_mul (by omega : 2*precision N+69 ≤ 169) (Nat.pow_le_pow_left hr 3)
    omega
  have hk' : 2^(5*d-6) ≤ N.sqrt := by
    by_contra! hx
    rw [Nat.sqrt_lt,← pow_add] at hx
    have hd : 6 ≤ d := by omega
    have hh : N+2 ≤ 2^(10*d-10) := by
      have ha := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show (5*d-6)+(5*d-6)+1 ≤ 10*d-10 by omega)
      rw [pow_succ] at ha
      omega
    have : precision N ≤ 10*d-10 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hh
    unfold d at this h
    omega
  have hr : 2*precision N+69 ≤ 4*2^d := by
    have ha : 20*d+69 ≤ 4*2^d := by
      have hd : 6 ≤ d := by omega
      clear_value d
      clear hp hk hk' h
      induction d, hd using Nat.le_induction with
      | base => decide
      | succ d hd ih => rw [pow_succ]; omega
    omega
  refine (Nat.mul_le_mul_right _ hr).trans ?_
  change 4*2^d*(2^d)^3 ≤ 6*N.sqrt
  rw [← pow_mul,mul_assoc,← pow_add]
  have hh : 2^(d+d*3) ≤ N.sqrt := le_trans (pow_le_pow_right₀ (by decide) (by omega)) hk'
  omega

theorem leafDamping (hN : 2^32 ≤ N) : (2*precision N+69)*rad N^3 ≤ 10*N.sqrt := by
  by_cases hn : 2^40 ≤ N
  · have := largeLeafDamping hn; omega
  by_cases hx : N = 2^40-1
  · have hp : precision N ≤ 41 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
    have hr : rad N ≤ 32 := Nat.pow_le_pow_right (by decide)
      (show (precision N+9)/10 ≤ 5 by omega)
    have hk : 2^19 ≤ N.sqrt := by by_contra! h; rw [Nat.sqrt_lt] at h; omega
    have := Nat.mul_le_mul (by omega : 2*precision N+69 ≤ 151) (Nat.pow_le_pow_left hr 3)
    omega
  have hp : precision N ≤ 40 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
  have hr : rad N ≤ 16 := Nat.pow_le_pow_right (by decide)
    (show (precision N+9)/10 ≤ 4 by omega)
  have hk : 2^16 ≤ N.sqrt := by by_contra! h; rw [Nat.sqrt_lt] at h; omega
  have hh := Nat.mul_le_mul (by omega : 2*precision N+69 ≤ 149) (Nat.pow_le_pow_left hr 3)
  omega

theorem leafImag (hn : 2^32 ≤ N) (hl : l ≤ N.sqrt) :
    |depth N/(2*π)*l| *growthR N^3 ≤ 1 := by
  have hN : 2 ≤ N := by omega
  have hg : 0 < grid N := by have := (gridBounds _ hN).1; omega
  have he : depth N/(2*π) = (2*(precision N:ℝ)+69)/(9*grid N) := by
    unfold depth
    field_simp [Real.pi_ne_zero]
    ring
  have hc : (2*(precision N:ℝ)+69)*growthR N^3 ≤ 10*N.sqrt := by
    rw [← radEq]; exact_mod_cast leafDamping hn
  have hs : 3*(N.sqrt:ℝ)^2 ≤ 2*grid N := by
    exact_mod_cast (show 3*N.sqrt^2 ≤ 2*grid N by rw [sq]; linarith [Nat.sqrt_le N,(gridBounds _ hN).2.2])
  rw [he,abs_of_nonneg (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hh : (l:ℝ) ≤ N.sqrt := by exact_mod_cast hl
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) l),
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) N.sqrt),hs,Nat.cast_nonneg (α:=ℝ) (grid N)]

theorem leafFit {x : ℝ} {n : ℕ} (ht : |x/leafD N| + 1 ≤ n) :
    round (x/leafD N) ∈ axisZ n := by
  have hh : |(round (x/leafD N):ℝ)| ≤ n := by
    have hu := abs_sub_round (x/leafD N)
    rw [abs_sub_comm] at hu
    have hv := abs_sub_le (round (x/leafD N):ℝ) (x/leafD N) 0
    simp only [sub_zero] at hv
    linarith only [hv,hu,ht]
  exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast hh : |round (x/leafD N)| ≤ (n:ℤ)))
def leafKeys (N : ℕ) : Finset LeafKey :=
  (axisZ (8193*rad N^3) ×ˢ axisZ 16385) ×ˢ
  (axisZ (16385*rad N^5) ×ˢ { (leafDigit N (leafB N 0)).2 })

theorem leafKeyFits (hn : 2^32 ≤ N) (hl : l ≤ N.sqrt) (s : ℕ) :
    leafKey N s l ∈ leafKeys N := by
  have hr : 1 ≤ growthR N := one_le_pow₀ (by norm_num)
  have he (x : ℝ) : |x/leafD N| = 16384*|x| *growthR N^3 := by
    rw [abs_div,abs_of_pos (show 0 < leafD N from half_pos (gPositive N))]
    unfold leafD leafG leafH
    ring_nf; rw [inv_inv]
  refine mem_product.mpr ⟨mem_product.mpr ⟨leafFit ?_,leafFit ?_⟩,
    mem_product.mpr ⟨leafFit ?_,mem_singleton.mpr ?_⟩⟩
  · rw [he]
    simp [leafA,phaseRate,tag,radEq]
    linarith only [mul_le_mul_of_nonneg_right (abs_sub_round (angle N s*l))
      (show 0 ≤ growthR N^3 by positivity),one_le_pow₀ (n:=3) hr]
  · rw [he]
    simp [leafA,phaseRate]
    have hi := leafImag hn hl
    simp only [abs_mul, Nat.abs_cast] at hi
    linarith only [hi]
  · rw [he]
    simp [leafB,phaseRate,radEq,abs_mul]
    have hh := mul_le_mul (abs_sub_round (angle N s)) (leafLength N) (by positivity) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ growthR N^3 by positivity),one_le_pow₀ (n:=5) hr]
  · simp [leafKey,leafDigit,leafB,phaseRate]

end Rectangles.Analysis.Line
