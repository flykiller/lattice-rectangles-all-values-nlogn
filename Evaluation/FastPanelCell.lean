import FastPanelSnap

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

noncomputable section

def center (N t i j : ℕ) := point N (i*pitch N t) (j*arcPitch N t)
def closest (N t j r : ℕ) := center N t (j/pitch N t) (r/arcPitch N t)

theorem product {a b u v : ℂ} (ha : ‖a‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖a*b-u*v‖ ≤ ‖a-u‖ + ‖b-v‖ := by
  rw [show a*b-u*v = (a-u)*v + a*(b-v) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hv)
    (mul_le_of_le_one_left (norm_nonneg _) ha)

theorem gap (N t j r : ℕ) :
    ‖point N j r - closest N t j r‖ ≤
      ((pitch N t-1:ℕ):ℝ) * (3*(pace N:ℝ)/(4*grid N)) +
      ((arcPitch N t-1:ℕ):ℝ) * (13/(2*grid N)) := by
  change ‖point N j r - point N (lower (pitch N t) j) (lower (arcPitch N t) r)‖ ≤ _
  rw [point,point,← sub_mul,norm_mul,norm_pow,unitRoot,one_pow,mul_one]
  refine (product (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (radial N))
    (by rw [norm_pow,unitRoot,one_pow])).trans ?_
  refine (add_le_add (snap (radial N) (pitchPos _ _) _) (snap (unitRoot N).le (arcPitchPos _ _) _)).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (inward N) (by positivity))
    (mul_le_mul_of_nonneg_left (turn N) (by positivity))

theorem within (_hn : 2^32 ≤ N) (t j r : ℕ) :
    N.sqrt * ‖point N j r - closest N t j r‖ ≤ stepSize t := by
  have hm : (0:ℝ) < grid N := by exact_mod_cast (gridAll N).1
  have h : 3*(N.sqrt : ℝ) * (((pitch N t-1:ℕ):ℝ) * ((2:ℝ)^t * pace N)) ≤ 2*grid N := by
    have hu := (Nat.mul_le_mul_left N.sqrt (budget N t)).trans (Nat.sqrt_le N)
    have he : 3*N.sqrt*((pitch N t-1)*(2^t*pace N)) ≤ 2*grid N := by
      rw [Nat.mul_assoc]
      have := (gridAll N).2
      omega
    exact_mod_cast he
  have ha : ((arcPitch N t-1:ℕ):ℝ) * (13*N.sqrt*(2:ℝ)^t) ≤ grid N := by
    exact_mod_cast arcBudget N t
  refine (mul_le_mul_of_nonneg_left (gap N t j r) (by positivity : 0 ≤ (N.sqrt:ℝ))).trans ?_
  unfold stepSize
  field_simp
  linarith only [h,ha]

end

end Rectangles.Analysis.Digits.Fast.Panel
