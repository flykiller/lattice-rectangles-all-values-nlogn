import FastRegQuery
import LineRead
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Finset Real Window
open scoped Classical
variable {N s b : ℕ}

def index (r : Row) (i : ℕ) := r.start + r.step*i
def support (r : Row) := (range (r.last+1)).image (index r)
def phaseAt (N s b : ℕ) (l : ℤ) : ℂ :=
  -((b:ℝ)*depth N:ℝ) + ((turns N s b - (l:ℝ)) * (2*π):ℝ)*Complex.I
def α (N s : ℕ) (r : Row) := phaseAt N s r.start r.base
def β (N s : ℕ) (r : Row) := phaseAt N s r.step r.delta
def slope (N : ℕ) (p : Bool) (r : Row) : ℂ := if p then (r.step:ℂ)/N.sqrt else 0

def good (N s : ℕ) (r : Row) := 0 < r.start ∧ 0 < r.step ∧ index r r.last ≤ N.sqrt ∧
    ‖α N s r‖ ≤ 1/(16*growthR N) ∧ ‖α N s r + β N s r*r.last‖ ≤ 1/(16*growthR N)

theorem phaseEq (N s b : ℕ) (l : ℤ) :
    Complex.exp (phaseAt N s b l) = safePoint N s ^ b := by
  rw [safePointExp,phase,← Complex.exp_nat_mul]
  have h : phaseAt N s b l = ((2:ℕ):ℂ)*(safeArg N s b*Complex.I) +
      ((round (turns N s b)-l:ℤ):ℂ)*(2*π*Complex.I) := by
    unfold phaseAt safeArg centered
    push_cast
    rw [add_mul _ _ Complex.I,mul_assoc _ Complex.I Complex.I,Complex.I_mul_I]
    ring
  rw [h,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem affine (N s : ℕ) (r : Row) (i : ℕ) :
    α N s r + β N s r * i = phaseAt N s (index r i) (r.base+r.delta*i) := by
  unfold α β phaseAt index turns
  push_cast
  ring

theorem weightEq (N : ℕ) (p : Bool) (r : Row) (i : ℕ) :
    wt N p r.start + slope N p r * i = wt N p (index r i) := by
  cases p <;> simp [wt,slope,index]; ring

theorem minPhase (hN : 2 ≤ N) (s : ℕ) (hb : 0 < b) (l : ℤ) :
    1/(N:ℝ) ≤ ‖phaseAt N s b l‖ := by
  have hm : 0 < grid N := by have := (gridBounds N hN).1; omega
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hc : (grid N:ℝ) ≤ 4*N := by exact_mod_cast (gridBounds N hN).2.1
  have hp : 0 < depth N := by unfold depth; positivity
  have he : 1/(N:ℝ) ≤ depth N := by
    rw [depth,div_le_div_iff₀ hn (by positivity)]
    have hh : 36 ≤ 2*π*(2*((precision N:ℝ)+32)+5) := by
      linarith only [pi_gt_d4,mul_nonneg pi_pos.le (Nat.cast_nonneg (α := ℝ) (precision N))]
    linarith only [hc,mul_le_mul_of_nonneg_right hh hn.le]
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  simp [phaseAt,abs_mul,abs_of_pos hp]
  simpa only [one_div] using he.trans (le_mul_of_one_le_left hp.le (show (1:ℝ) ≤ b by exact_mod_cast hb))

theorem ends {a d : ℂ} {n i : ℕ} {u : ℝ} (hi : i ≤ n)
    (h0 : ‖a‖ ≤ u) (hn : ‖a+d*n‖ ≤ u) : ‖a+d*i‖ ≤ u := by
  by_cases h : n = 0
  · simpa [show i = 0 by omega] using h0
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
  have he : (n:ℂ)*(a+d*i) = ((n-i:ℕ):ℂ)*a + i*(a+d*n) := by
    rw [Nat.cast_sub hi]; ring
  rw [← Complex.norm_natCast (n := n),← norm_mul,he]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_natCast]
  refine (add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ ((n-i:ℕ):ℝ)))
    (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (i:ℝ)))).trans_eq ?_
  rw [Nat.cast_sub hi]; ring

def rowRead (N s : ℕ) (w p : Bool) (r : Row) :=
  lookup w (growthR N) (α N s r) (β N s r) (wt N p r.start) (slope N p r) r.last

theorem rowBound (hN : 2 ≤ N) (w p : Bool) {r : Row} (h : good N s r) :
    ‖rowRead N s w p r - ∑ b ∈ support r, targetRow N s w p b‖ ≤
      (support r).card * (tolerance N s / N.sqrt) := by
  obtain ⟨hb,hd,hk,hl,hu⟩ := h
  have hh : Function.Injective (index r) := by
    intro i j he
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)
  have he : ∑ b ∈ support r, targetRow N s w p b =
      value w (α N s r) (β N s r) (wt N p r.start) (slope N p r) r.last := by
    rw [support,sum_image hh.injOn,value]
    apply sum_congr rfl
    intro i _
    rw [weightEq,affine,targetRow,source,kernel,phaseEq]
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx : β N s r ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (minPhase hN s hd r.delta))
  rw [he,support,card_image_of_injective _ hh,card_range,Nat.cast_add,Nat.cast_one]
  refine lookupBudget hN s w _ _ _ _ hx _ ?_ ?_ ?_
  · intro i hi
    rw [weightEq]
    exact wtBound _ _ ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _).trans hk)
  · intro i _
    rw [affine]
    exact minPhase hN s (by unfold index; omega) _
  · intro i hi
    exact ends hi hl hu

end Rectangles.Analysis.Line
