import AllWindows
noncomputable section
namespace Rectangles.Analysis.Radix
open Finset

def dft (d : ℕ) (z : ℂ) (x : ℕ → ℂ) (k : ℕ) :=
  ∑ i ∈ range (2^d), x i * (z^k)^i

def fft (B : ℕ) : ℕ → ℂ → (ℕ → ℂ) → ℕ → ℂ
  | 0, _, x, _ => x 0
  | d+1, z, x, k =>
    let a := fft B d (z^2) (fun i => x (2*i)) (k % 2^d)
    let b := fft B d (z^2) (fun i => x (2*i+1)) (k % 2^d)
    quant B (a + quant B (z^k) * b)

theorem splitSum (f : ℕ → ℂ) (m : ℕ) :
    ∑ i ∈ range (m*2), f i =
    (∑ i ∈ range m, f (2*i)) + ∑ i ∈ range m, f (2*i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m+1)*2 = m*2+1+1 by omega, sum_range_succ,sum_range_succ,ih,
        sum_range_succ,sum_range_succ,mul_comm m 2]
    ring

theorem decompose (d k : ℕ) (z : ℂ) (hz : z^(2^(d+1)) = 1) (x : ℕ → ℂ) :
    dft (d+1) z x k =
    dft d (z^2) (fun i => x (2*i)) (k % 2^d) +
    z^k * dft d (z^2) (fun i => x (2*i+1)) (k % 2^d) := by
  have he : (z^2)^(k % 2^d) = (z^k)^2 := by
    have e : (z^2)^(2^d) = 1 := by rw [← pow_mul, mul_comm, ← pow_succ,hz]
    rw [← pow_mul z k 2,mul_comm k 2,pow_mul]
    conv_rhs => arg 2; rw [← Nat.mod_add_div k (2^d)]
    rw [pow_add,pow_mul,e,one_pow,mul_one]
  unfold dft
  rw [pow_succ 2 d,splitSum,he,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [pow_mul]
  · apply sum_congr rfl
    intro i _
    rw [pow_succ,pow_mul]
    ring

theorem magnitude {d : ℕ} {z : ℂ} {A : ℝ} {x : ℕ → ℂ} (hz : ‖z‖ = 1)
    (hx : ∀ i < 2^d, ‖x i‖ ≤ A) (k : ℕ) : ‖dft d z x k‖ ≤ 2^d*A := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => A) ?_).trans_eq ?_)
  · intro i hi
    simpa [norm_mul,norm_pow,hz] using hx i (mem_range.mp hi)
  · simp

/-- For d ≤ B the perturbation of a rotation consumes at most one
additional unit in the normalized error bound at each level. -/
def growth (B d : ℕ) := if d ≤ B then 2^d*((d:ℝ)+1) else 4^d

theorem growthBase (B : ℕ) : growth B 0 = 1 := by simp [growth]

theorem growthLe (B d : ℕ) : growth B d ≤ 4^d := by
  unfold growth
  split
  · have hh : (d:ℝ)+1 ≤ 2^d := by exact_mod_cast Nat.lt_two_pow_self
    calc
      _ ≤ (2:ℝ)^d * 2^d := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = 4^d := by rw [← mul_pow]; norm_num
  · exact le_rfl

theorem growthStep (B d : ℕ) :
    (2+stepSize B)*growth B d + 2^d ≤ growth B (d+1) := by
  by_cases hd : d+1 ≤ B
  · have hh : (d:ℝ)+1 ≤ 2^B := by
      exact_mod_cast (hd.trans (Nat.lt_two_pow_self (n:=B)).le)
    have h : stepSize B*((d:ℝ)+1) ≤ 1 := by
      rw [stepSize,inv_mul_le_iff₀ (by positivity),mul_one]
      exact hh
    rw [growth,ite_eq_left (show d ≤ B by omega),growth,ite_eq_left hd,pow_succ,Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^d)]
  · have hs : stepSize B ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have ht : 0 ≤ stepSize B := by unfold stepSize; positivity
    have hu := mul_le_mul_of_nonneg_left (growthLe B d) (show 0 ≤ 2+stepSize B by linarith)
    conv => rhs; rw [growth,ite_eq_right hd,pow_succ]
    linarith only [hu,mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (4:ℝ)^d),
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 4) d]

theorem growthBound {A v : ℝ} (B d : ℕ) (ha : 0 ≤ A) (hv : v ≤ 2^d*A) :
    (2+stepSize B)*(growth B d*(A+1)*stepSize B) + stepSize B*(v+1) ≤
      growth B (d+1)*(A+1)*stepSize B := by
  have hu : 0 ≤ stepSize B := by unfold stepSize; positivity
  have h := mul_le_mul_of_nonneg_right (growthStep B d) (show 0 ≤ (A+1)*stepSize B by positivity)
  have he := mul_le_mul_of_nonneg_left (add_le_add hv
    (one_le_pow₀ (n:=d) (by norm_num : (1:ℝ) ≤ 2))) hu
  linarith only [h,he]

theorem perturbed {a b c e w t : ℂ} {E : ℝ} (B : ℕ) (hw : ‖w‖ = 1)
    (ht : ‖t-w‖ ≤ stepSize B) (ha : ‖a-c‖ ≤ E) (hb : ‖b-e‖ ≤ E) :
    ‖quant B (a+t*b) - (c+w*e)‖ ≤ (2+stepSize B)*E + stepSize B*(‖e‖+1) := by
  have hu : 0 ≤ stepSize B := by unfold stepSize; positivity
  have hq : ‖t‖ ≤ 1+stepSize B := by
    have h := norm_add_le (t-w) w
    rw [sub_add_cancel] at h
    linarith
  refine (norm_sub_le_norm_sub_add_norm_sub _ (a+t*b) _).trans ?_
  rw [show a+t*b-(c+w*e) = a-c+t*(b-e)+(t-w)*e by ring]
  have h2 : ‖t*(b-e)‖ ≤ (1+stepSize B)*E := by
    rw [norm_mul]
    exact mul_le_mul hq hb (norm_nonneg _) (by positivity)
  have h3 : ‖(t-w)*e‖ ≤ stepSize B*‖e‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  exact (add_le_add (quantBound B _) (norm_add_le_of_le (norm_add_le_of_le ha h2) h3)).trans_eq (by ring)

theorem butterfly {a b c e w : ℂ} {E : ℝ} (B : ℕ) (hw : ‖w‖ = 1)
    (ha : ‖a-c‖ ≤ E) (hb : ‖b-e‖ ≤ E) :
    ‖quant B (a + quant B w * b) - (c+w*e)‖ ≤
    (2+stepSize B)*E + stepSize B*(‖e‖+1) :=
  perturbed B hw (quantBound B w) ha hb

theorem error (B d : ℕ) {z : ℂ} {A : ℝ} {x y : ℕ → ℂ} (ha : 0 ≤ A)
    (hz : ‖z‖ = 1) (hp : z^(2^d) = 1)
    (hx : ∀ i < 2^d, ‖x i‖ ≤ A) (hy : ∀ i < 2^d, ‖y i - x i‖ ≤ stepSize B)
    (k : ℕ) :
    ‖fft B d z y k - dft d z x k‖ ≤ growth B d * (A+1) * stepSize B := by
  have hu : 0 ≤ stepSize B := by unfold stepSize; positivity
  induction d generalizing z x y k with
  | zero =>
    simpa [fft,dft,growthBase] using (hy 0 (by simp)).trans
      (le_mul_of_one_le_left hu (show 1 ≤ A+1 by linarith))
  | succ d ih =>
    have hz' : ‖z^2‖ = 1 := by simp [norm_pow,hz]
    have hp' : (z^2)^(2^d) = 1 := by rw [← pow_mul,mul_comm,← pow_succ,hp]
    rw [pow_succ 2 d] at hx hy
    have even := ih (x := fun i => x (2*i)) (y := fun i => y (2*i)) hz' hp'
      (fun i hi => hx _ (by omega)) (fun i hi => hy _ (by omega)) (k % 2^d)
    have odd := ih (x := fun i => x (2*i+1)) (y := fun i => y (2*i+1)) hz' hp'
      (fun i hi => hx _ (by omega)) (fun i hi => hy _ (by omega)) (k % 2^d)
    have hm := magnitude (x := fun i => x (2*i+1)) (d := d) hz'
      (fun i hi => hx _ (by omega)) (k % 2^d)
    rw [fft,decompose d k z hp]
    refine (butterfly B (w := z^k) (by simp [norm_pow,hz]) even odd).trans ?_
    exact growthBound B d ha hm

def combines : ℕ → ℕ
  | 0 => 0
  | d+1 => 2 * combines d + 2^(d+1)

theorem combinesEq (d : ℕ) : combines d = d * 2^d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [combines,ih,pow_succ]; ring

end Rectangles.Analysis.Radix
