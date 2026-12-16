import FastSampleCore
import FastLeafSource
namespace Rectangles.Analysis.Digits.Fast.LeafBank
open Line Line.Fixed Safe Far
open Line.ZTransform
open Nodal (orders)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}

theorem scalarExact {x : ℝ} {v : ℤ} {g : ℕ}
    (h : |(v:ℝ)/2^(b+g)-x| ≤ stepSize (b+g)) (ok : stable g v = true) :
    nearest v (2^g) = round (x*2^b) := by
  have h' := (abs_le.mp h)
  have ht : (v:ℝ)-1 ≤ x*2^(b+g) ∧ x*2^(b+g) ≤ (v:ℝ)+1 := by
    have hp : (0:ℝ) < 2^(b+g) := by positivity
    rw [stepSize,← one_div] at h'
    have h₁ := (le_div_iff₀ hp).mp (show (v:ℝ)/2^(b+g)-x ≤ 1/2^(b+g) from h'.2)
    have h₂ := (le_div_iff₀ hp).mp (show x-(v:ℝ)/2^(b+g) ≤ 1/2^(b+g) by linarith only [h'.1])
    rw [sub_mul,div_mul_cancel₀ _ hp.ne'] at h₁ h₂
    constructor <;> linarith only [h₁,h₂]
  rw [pow_add,← mul_assoc] at ht
  simp only [stable,decide_eq_true_eq,nearestEq _ _ (by positivity : 0 < (2:ℤ)^g),
    round_eq] at ok ⊢
  push_cast at ok ⊢
  have hg : (0:ℝ) < 2^g := by positivity
  have mono {y : ℝ} (hy : (v:ℝ)-1 ≤ y*2^g ∧ y*2^g ≤ (v:ℝ)+1) :
      ⌊y+1/2⌋ = ⌊((v:ℝ)-1)/2^g+1/2⌋ := by
    apply le_antisymm
    · rw [ok]
      exact Int.floor_mono (add_le_add_left ((le_div_iff₀ hg).mpr hy.2) _)
    · exact Int.floor_mono (add_le_add_left ((div_le_iff₀ hg).mpr hy.1) _)
  rw [mono ht]
  apply mono
  rw [div_mul_cancel₀ _ hg.ne']
  constructor <;> linarith

theorem probeExact {u : Code} {z : ℂ} (h : Good u z) (ok : (probe b k u).2 = true) :
    (probe b k u).1 = encode b z := by
  have hp := h.accurate (b+k)
  have he := (Complex.abs_re_le_norm _).trans hp
  have hi := (Complex.abs_im_le_norm _).trans hp
  simp only [probe,Bool.and_eq_true] at ok
  exact Prod.ext (scalarExact he ok.1) (scalarExact hi ok.2)

