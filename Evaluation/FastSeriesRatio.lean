import FastSeriesQuery
import RoundBasic
import FastFieldCore
import FastRegQuery
import FastRegCore
import FastLeafRead
namespace Rectangles.Analysis.Digits.Fast.Series
open Line Line.Fixed Safe Far
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N m d j n : ℕ}

-- The factor 2π/(9*grid*m) cancels from the quotient α/β.



theorem rawPhaseEq (N : ℕ) (x : ℤ) (hm : 0 < m) (b : ℕ) (u : ℤ) :
    Nodal.phaseAt N ((x:ℝ)/m) b u =
      (factor N m:ℂ)*asC (rawPhase N x m b u) := by
  have hg : (Short.modulus N:ℝ) = grid N := by simp [Short.modulus,grid]
  have hp : (0:ℝ) < grid N := by exact_mod_cast (gridAll N).1
  apply Complex.ext <;>
    simp only [Nodal.phaseAt,Nodal.turns,asC,rawPhase,Complex.add_re,Complex.add_im,
      Complex.neg_re,Complex.neg_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,zero_mul,mul_zero,add_zero,sub_zero,neg_zero,mul_one,zero_add] <;>
    simp only [factor,depth,precision] <;> push_cast
  all_goals try rw [hg]
  all_goals field_simp
  ring

noncomputable def val (f : Fraction) : ℂ :=
  ⟨(f.re:ℝ)/f.den,(f.im:ℝ)/f.den⟩


theorem ratioZEq (u v : VecZ) : val (ratioZ u v) = asC u / asC v := by
  apply Complex.ext <;>
    simp [val,ratioZ,asC,Complex.div_re,Complex.div_im,Complex.normSq_apply,pow_two,add_div,sub_div]

theorem positive (N : ℕ) (x : ℤ) (hm : 0 < m) (r : Row) (hs : 0 < r.step) :
    0 < (ratio N x m r).den := by
  simp only [ratio,ratioZ,rawPhase,even_two.neg_pow]
  positivity

theorem ratioEq (N : ℕ) (x : ℤ) (hm : 0 < m) (r : Row) :
    val (ratio N x m r) = Nodal.α N ((x:ℝ)/m) r / Nodal.β N ((x:ℝ)/m) r := by
  have hg := (gridAll N).1
  have hf : factor N m ≠ 0 := by unfold factor; positivity
  rw [ratio,ratioZEq,Nodal.α,Nodal.β,rawPhaseEq N x hm,rawPhaseEq N x hm,
      mul_div_mul_left _ _ (by exact_mod_cast hf : (factor N m:ℂ) ≠ 0)]

theorem closestEq {f : Fraction} (h : 0 < f.den) (n : ℕ) :
    closest f n = min n (round (-(val f).re)).toNat := by
  simp only [closest,nearestEq _ _ h,Int.cast_neg,neg_div,val]

theorem moveEq {f : Fraction} (h : 0 < f.den) (i : ℕ) : val (move f i) = val f+i := by
  have hp : (0:ℝ) < f.den := by exact_mod_cast h
  apply Complex.ext <;> simp [val,move,add_div,mul_comm (f.den:ℝ),hp.ne']

theorem oppositeEq (f : Fraction) : val (opposite f) = -val f := by
  apply Complex.ext <;> simp [val,opposite,neg_div]

end Rectangles.Analysis.Digits.Fast.Series
