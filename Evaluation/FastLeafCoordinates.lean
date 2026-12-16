import FastFieldCore
import FastLeafAddress
namespace Rectangles.Analysis.Digits.Fast.Short
open Line Line.Fixed Safe Far
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
variable {N l n m d j : ℕ}

-- Rational angular coordinates allow both grid points and rounded tree nodes.



def fetchZ (N : ℕ) (T : Cache) (x : ℤ) (m l : ℕ) : Leaf :=
  let k := key N x m l
  let a := T.getD (k.1.1 + (8193*radius N^3 : ℕ)).toNat #[]
  let b := a.getD (k.1.2 + 16385).toNat #[]
  b.getD (k.2.1 + (16385*radius N^5 : ℕ)).toNat ⟨#[],#[]⟩

def readZ (N : ℕ) (T : Cache) (x : ℤ) (m l n d j : ℕ) : VecZ × VecZ :=
  let a := (fetchZ N T x m l).cells
  let b := (a.getD d #[]).getD j (#[],#[])
  (b.1.getD n 0,b.2.getD n 0)

theorem horizontalEq (N : ℕ) (x : ℤ) (hm : 0 < m) (r : ℕ) :
    horizontal N x m r = round (((x:ℝ)/m - round ((x:ℝ)/m))*r/leafD N) := by
  have hr : (radius N:ℝ) = growthR N := radEq N
  have hy : 0 < growthR N := by unfold growthR; positivity
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  rw [horizontal,nearestEq _ _ (by positivity),nearestEq _ _ (by positivity)]
  congr 1
  push_cast
  rw [hr]
  unfold leafD leafG leafH
  field_simp
  ring

theorem verticalEq (N r : ℕ) :
    vertical N r = round (depth N/(2*Real.pi)*r/leafD N) := by
  have hm : 0 < modulus N := by unfold modulus; positivity
  have hg : (modulus N:ℝ) = grid N := by simp [modulus,grid]
  have hp : (0:ℝ) < grid N := by exact_mod_cast (gridAll N).1
  have hr : (radius N:ℝ) = growthR N := radEq N
  have hy : 0 < growthR N := by unfold growthR; positivity
  have hpi := Real.pi_pos
  rw [vertical,nearestEq _ _ (by positivity)]
  congr 1
  push_cast
  rw [hg,hr]
  unfold leafD leafG leafH depth precision
  field_simp
  ring

theorem keyEq (N : ℕ) (x : ℤ) (hm : 0 < m) (l : ℕ) :
    key N x m l = Nodal.leafKey N ((x:ℝ)/m) l := by
  have he : (x:ℝ)/m*l = ((x*l:ℤ):ℝ)/m := by push_cast; ring
  simp only [Nodal.leafKey,leafDigit,Nodal.leafA,Nodal.leafB,Nodal.phaseRate,
    Complex.sub_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.intCast_re,Complex.intCast_im,Complex.mul_im,Complex.sub_im,
    mul_zero,sub_zero,zero_add,Nodal.angle,Line.tag,he,key,
    horizontalEq N _ hm,verticalEq,Nat.cast_one,mul_one,show width N = leafM N from rfl]


end Rectangles.Analysis.Digits.Fast.Short
