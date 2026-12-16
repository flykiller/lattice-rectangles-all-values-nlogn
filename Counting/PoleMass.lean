import KernelMass
noncomputable section
namespace Rectangles.Analysis.Spread
open Finset Real Poles Counts
open scoped Classical

variable {N K a j : ℕ}

def major (ord : Bool) (a : ℕ) (z : ℂ) : ℝ :=
  if ord then (1+‖geom z‖)/a else 2*(1+‖geom z‖+‖moment z‖)
def side (ord : Bool) (a j : ℕ) (r : ℂ) :=
  if r^a = 1 then major ord a (r^j) else 0
theorem sidePos (ord : Bool) (a j : ℕ) (r : ℂ) : 0 ≤ side ord a j r := by
  unfold side major
  split_ifs <;> positivity

theorem scalarBound (hN : 0 < N) (w : Bool) (p : Pair) (hp : 0 < p.1) :
    ‖scalar (weights N) (Nat.sqrt N) w p‖ ≤ (p.1:ℝ) := by
  obtain ⟨hl,hu⟩ := actualWeights N hN
  have he : |phi (Nat.sqrt N) (weights N) p.1| ≤ 1 := by
    refine abs_le.mpr ⟨le_trans (by norm_num : (-1:ℝ) ≤ 0) ?_,?_⟩
    · exact sum_nonneg fun i _ => by split; exact hl i; exact le_rfl
    · refine le_trans ?_ hu.le
      apply sum_le_sum
      intro i _
      split
      · exact le_rfl
      · exact hl i
  rw [scalar,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) he).trans ?_
  cases w
  · simpa [factor] using (show (1:ℝ) ≤ p.1 by exact_mod_cast hp)
  · simp [factor]

theorem commonBound (ord w : Bool) (ha : 0 < a) (hj : a ≤ j) (hu : j ≤ 2*a)
    (r : ℂ) (hr : r^a = 1) (hs : r^j = 1) :
    a * ‖column ord w a j r‖ ≤ major ord a (r^j) := by
  have h : (0:ℝ) < a := by exact_mod_cast ha
  have hl : (a:ℝ) ≤ j := by exact_mod_cast hj
  have hh : (j:ℝ) ≤ 2*a := by exact_mod_cast hu
  have hp : (0:ℝ) < j := lt_of_lt_of_le h hl
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (1:ℝ) ≤ j := h1.trans hl
  cases ord <;> cases w <;> simp [column,p1,p2,hr,hs,major,geom,moment]
  · refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) h.le).trans ?_
    simp only [norm_neg,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_ofNat,norm_one]
    simp only [one_div,norm_inv,Complex.norm_natCast,Complex.norm_ofNat]
    field_simp

    nlinarith
  · refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) h.le).trans ?_
    simp only [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_ofNat,norm_pow]
    simp only [norm_inv,Complex.norm_natCast,Complex.norm_ofNat]
    field_simp

    nlinarith only [mul_le_mul_of_nonneg_right hh hp.le,
      mul_le_mul_of_nonneg_right hl h.le, mul_nonneg h.le hp.le]

  all_goals field_simp; linarith

theorem pairPoint (ord w : Bool) (ha : 0 < a) (hj : a ≤ j) (hu : j ≤ 2*a)
    (r : ℂ) :
    a * ‖column ord w a j r‖ ≤ side ord a j r + side ord j a r := by
  have h : (0:ℝ) < a := by exact_mod_cast ha
  have hl : (a:ℝ) ≤ j := by exact_mod_cast hj
  have hh : (j:ℝ) ≤ 2*a := by exact_mod_cast hu
  have hp : (0:ℝ) < j := lt_of_lt_of_le h hl
  by_cases hr : r^a = 1
  · refine le_add_of_le_of_nonneg ?_ (sidePos _ _ _ _)
    rw [side,ite_eq_left hr]
    by_cases hs : r^j = 1
    · exact commonBound ord w ha hj hu r hr hs
    cases ord <;> cases w <;>
      simp [column,p1,p2,hr,hs,major,norm_pow]
    all_goals field_simp
    all_goals
      nlinarith only [norm_nonneg (geom (r^j)),norm_nonneg (moment (r^j)),
        mul_le_mul_of_nonneg_right hh (norm_nonneg (moment (r^j))),
        mul_nonneg h.le (norm_nonneg (geom (r^j))), h.le, show 0 ≤ (a:ℝ)^2*‖geom (r^j)‖ by positivity,sq_nonneg (a:ℝ)]
  · refine le_add_of_nonneg_of_le (sidePos _ _ _ _) ?_
    by_cases hs : r^j = 1
    · cases ord <;> cases w <;>
        simp [column,p1,p2,hr,hs,side,major]
      all_goals try positivity
      all_goals rw [← mul_div_assoc,div_le_iff₀ hp]; nlinarith [norm_nonneg (geom (r^a)),norm_nonneg (moment (r^a))]
    · cases ord <;> simp [side,hs,column,p1,p2,hr]

end Rectangles.Analysis.Spread
