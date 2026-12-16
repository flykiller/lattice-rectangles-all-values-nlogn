import FastIndexPath
import FastLeafRead
import SamplePath
namespace Rectangles.Analysis.Digits.Fast.Strip
open Line Line.Fixed Safe Far
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
variable {N s m l r : ℕ} {D : ℤ}

open Nodal

theorem cutEq (I : Span) (a b : ℤ) : cut I a b = clip I a b := by
  by_cases hb : 0 < b
  · have hh : (0:ℝ) < b := by exact_mod_cast hb
    simp only [cut,clip,ite_eq_left hb,ite_eq_left hh,neg_div,Int.ceil_neg,floorRatio _ _ hb]
  by_cases hn : b < 0
  · have hh : (b:ℝ) < 0 := by exact_mod_cast hn
    have he : ⌊-(a:ℝ)/b⌋ = a/(-b) := by
      rw [← floorRatio _ _ (by omega),Int.cast_neg,div_neg,neg_div]
    simp only [cut,clip,ite_eq_right hb,ite_eq_right (not_lt.mpr hh.le),ite_eq_left hn,ite_eq_left hh,he]
  have h : b = 0 := by omega
  simp [cut,clip,h]

theorem cutScaled (I : Span) (a b : ℤ) (hD : 0 < D) :
    cut I a b = clip I ((a:ℝ)/D) ((b:ℝ)/D) := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hp : (0:ℝ) < b / (D:ℝ) ↔ (0:ℝ) < b := by rw [lt_div_iff₀ hd,zero_mul]
  have hn (t : ℤ) : t / (D:ℝ) < 0 ↔ (t:ℝ) < 0 := by rw [div_lt_iff₀ hd,zero_mul]
  simp only [cutEq,clip,hp,hn,← neg_div,div_div_div_cancel_right₀ hd.ne']

theorem limitsEq (p : Path) (l r : ℕ) (a : ℤ) (hD : 0 < D) (hm : 0 < m) (R : ℕ) :
    limits p l r a D m R = bounds p l r ((a:ℝ)/D) ((R:ℝ)/(2*m)) := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have h : 0 < 2*(m:ℤ)*D := by positivity
  unfold limits bounds
  dsimp only
  rw [cutScaled _ _ _ h,cutScaled _ _ _ h,cutEq,cutEq]
  push_cast
  congr 1
  · congr 1 <;> field_simp
  · field_simp
  · field_simp

end Rectangles.Analysis.Digits.Fast.Strip
