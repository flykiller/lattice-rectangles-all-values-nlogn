import SharedStrip
noncomputable section
namespace Rectangles.Analysis.Line
open Far Finset
open scoped Classical
variable {N M A B : ℕ}

def wideRealZ : ℕ := 4096*32+1
def wideZ (M : ℕ) := 4096*M+1
def axisZ (q : ℕ) := Icc (-(q:ℤ)) (q:ℤ)
def alphabetZ (N M : ℕ) :=
  axisZ (wideRealZ * rad N^2 * fineZ N) ×ˢ
  axisZ (wideZ M * (precision N+1) * fineZ N)
def keysZ (N M : ℕ) := alphabetZ N M ×ˢ alphabetZ N M

def keyRange (N M : ℕ) (z : ℂ) :=
  |z.re| ≤ 32 ∧ |z.im| ≤ M*((precision N:ℝ)+1)/(growthR N)^2

theorem digitFit {x : ℝ} {n : ℕ} (ht : |x/stepZ N| + 1 ≤ n) :
    round (x/stepZ N) ∈ axisZ n := by
  have hh : |(round (x/stepZ N):ℝ)| ≤ n := by
    have hu := abs_sub_round (x/stepZ N)
    rw [abs_sub_comm] at hu
    have hv := abs_sub_le (round (x/stepZ N):ℝ) (x/stepZ N) 0
    simp only [sub_zero] at hv
    linarith only [hv,hu,ht]
  exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast hh : |round (x/stepZ N)| ≤ (n:ℤ)))

theorem digitMem {z : ℂ} (h : keyRange N M z) : digitZ N z ∈ alphabetZ N M := by
  have hg : 1 ≤ growthR N := one_le_pow₀ (by norm_num)
  have hp : 0 < growthR N := by linarith
  have hf : (1:ℝ) ≤ fineZ N := by exact_mod_cast (fineBounds N).1
  have hf' : 0 < (fineZ N:ℝ) := by linarith
  refine mem_product.mpr ⟨digitFit ?_,digitFit ?_⟩
  · rw [abs_div,abs_of_pos (stepPos N)]
    refine (add_le_add_left (div_le_div_of_nonneg_right h.1 (stepPos N).le) 1 |>.trans ?_)
    unfold wideRealZ
    push_cast
    rw [radEq,stepZ,reserveZ,div_div_eq_mul_div,div_div_eq_mul_div,div_one]
    linarith only [one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=2) hg) hf]
  · rw [abs_div,abs_of_pos (stepPos N)]
    refine (add_le_add_left (div_le_div_of_nonneg_right h.2 (stepPos N).le) 1 |>.trans ?_)
    unfold wideZ
    push_cast
    rw [show (M*((precision N:ℝ)+1)/(growthR N)^2)/stepZ N =
        4096*M*((precision N:ℝ)+1)*fineZ N by rw [stepZ,reserveZ]; field_simp; ring]
    linarith only [one_le_mul_of_one_le_of_one_le (by simp : (1:ℝ) ≤ precision N+1) hf]

theorem axisSize {n : ℕ} (hn : 1 ≤ n) : (axisZ n).card ≤ 3*n := by
  rw [axisZ,Int.card_Icc]
  omega

theorem alphabetSize (N M : ℕ) :
    (alphabetZ N M).card ≤ 9*wideRealZ*wideZ M*(precision N+1)*rad N^2*fineZ N^2 := by
  have hf := (fineBounds N).1
  have hr : 1 ≤ rad N := Nat.one_le_pow _ _ (by decide)
  have hrw : 1 ≤ wideRealZ := by decide
  have hw : 1 ≤ wideZ M := by unfold wideZ; omega
  rw [alphabetZ,card_product]
  refine (Nat.mul_le_mul (axisSize (by apply Nat.one_le_iff_ne_zero.mpr; positivity)) (axisSize (by apply Nat.one_le_iff_ne_zero.mpr; positivity))).trans_eq ?_
  ring

theorem keysSize (N M : ℕ) :
    (keysZ N M).card ≤ 81*(wideRealZ*wideZ M)^2*(precision N+1)^2*rad N^4*fineZ N^4 := by
  rw [keysZ,card_product]
  exact (Nat.mul_le_mul (alphabetSize N M) (alphabetSize N M)).trans_eq (by ring)

def storeSize (N M A B : ℕ) (f : VecZ × VecZ → FieldZ) :=
  ∑ k ∈ keysZ N M, ∑ c ∈ orderCodes A B, (columnZ A B (f k) c).size

theorem storeBound (N M A B : ℕ) (f : VecZ × VecZ → FieldZ)
    (hs : (gridBox A B).card ≤ 192*rad N^2) :
    storeSize N M A B f ≤
      (81*6*192*193)*(wideRealZ*wideZ M)^2*(precision N+1)^2*(rad N^8*fineZ N^4) := by
  have hr : 1 ≤ rad N := Nat.one_le_pow _ _ (by decide)
  have hh : (gridBox A B).card+1 ≤ 193*rad N^2 := by nlinarith
  unfold storeSize
  refine (sum_le_sum (fun k _ => bankSpace A B (f k))).trans ?_
  rw [sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul (keysSize N M) (Nat.mul_le_mul (Nat.mul_le_mul_left 6 hs) hh)).trans_eq (by ring)

theorem dyadicCost (N : ℕ) :
    rad N^8*fineZ N^4 ≤ 2^(8+(13*precision N)/15) := by
  rw [rad,fineZ,← pow_mul,← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega)

end Rectangles.Analysis.Line
