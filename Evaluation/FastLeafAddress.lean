import FastRegQuery
import FastLeafPole
namespace Rectangles.Analysis.Digits.Fast.Short
open Line Line.Fixed Safe Far
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192


-- Quantize the fractional part of x/grid after multiplying by r.
def coord (N x r : ℕ) :=
  let m := modulus N
  nearest (((x:ℤ) - nearest x m*m)*r*16384*(radius N:ℤ)^3) m

def locations (N s l : ℕ) :=
  prefixes N ((coord N (s*l) 1,0),(coord N s (width N),0))

theorem coordEq (N x r : ℕ) :
    coord N x r = round (((x:ℝ)/grid N - round ((x:ℝ)/grid N))*r/leafD N) := by
  have hm : 0 < modulus N := by unfold modulus; positivity
  have hg : (modulus N:ℝ) = grid N := by simp [modulus,grid]
  have hp : (0:ℝ) < grid N := hg ▸ (by exact_mod_cast hm : 0 < (modulus N:ℝ))
  have hr : (radius N:ℝ) = growthR N := radEq N
  have hy : 0 < growthR N := by unfold growthR; positivity
  unfold coord
  dsimp only
  rw [nearestEq _ _ hm,nearestEq _ _ hm]
  congr 1
  push_cast
  rw [hg,hr]
  unfold leafD leafG leafH
  field_simp
  ring

theorem realDigits (N s l : ℕ) :
    (Line.leafKey N s l).1.1 = coord N (s*l) 1 ∧
    (Line.leafKey N s l).2.1 = coord N s (width N) := by
  have he : (s:ℝ)/grid N*l = ((s*l:ℕ):ℝ)/grid N := by push_cast; ring
  simp only [Line.leafKey,leafDigit,leafA,leafB,phaseRate,Complex.sub_re,Complex.mul_re,
    Complex.natCast_re,Complex.natCast_im,Complex.intCast_re,
    mul_zero,sub_zero,Line.angle,Line.tag,he,coordEq,Nat.cast_one,mul_one,
    show width N = leafM N from rfl,and_self]

theorem locationsEq (N s l : ℕ) (w : Bool) :
    locations N s l = (integerLeaf N w (Line.leafKey N s l)).tips := by
  obtain ⟨ha,hb⟩ := realDigits N s l
  rw [← tipsEq]
  simp only [locations,prefixes,update,near,liftAt,numAt,ha,hb]
  rfl

end Rectangles.Analysis.Digits.Fast.Short
