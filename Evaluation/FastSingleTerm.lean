import FastRegQuery
import FastSingleKernel
namespace Rectangles.Analysis.Digits.Fast.Single
open Line Line.Fixed Safe Far Level
open Interp (Answer)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b i c k : ℕ} {w p : Bool}


open Interp (exactZ weight)

theorem weightEq (N i : ℕ) (p : Bool) :
    Series.val (weight N p i).out = wt N p i := by
  cases p <;> apply Complex.ext <;>
    simp [Interp.weight,Interp.rational,Series.val,wt,Complex.div_natCast_re,Complex.div_natCast_im]

theorem termError (hn : 2 ≤ N) (s c : ℕ) (hi : i ≤ k) (w p : Bool) :
    ‖Series.val (term N s k c i w p (build N k (needed N (bits k c)))) -
      Nodal.targetRow N (Line.angle N s) w p i‖ ≤ stepSize c/4 := by
  have hw : ‖wt N p i‖ ≤ (↑(k+1:ℕ):ℝ) := by
    refine (Series.coefficientGood hn p i).bounded.trans ?_
    apply Nat.cast_le.mpr
    cases p <;> simp [Series.coefficient,divide,mul,num,inv]
    omega
  rw [term,Interp.Ball.productEq,weightEq,exactZ,Transfer.ratioEq,Nat.cast_one,div_one,
    Nodal.targetRow,← mul_sub,norm_mul]
  exact (mul_le_mul hw (queryError hn s _ hi w) (norm_nonneg _) (Nat.cast_nonneg _)).trans
    (extraStep c (k+1))


def lastIndex : Answer → ℕ
  | .one j => j
  | _ => 0

noncomputable def value (N s : ℕ) (w p : Bool) : Done → ℂ
  | .scalar x => Series.val x
  | .row r v q => Interp.decodeRow N s w p (.row r v q)

theorem finishError (hn : 2 ≤ N) (s c : ℕ) (w p : Bool) (v : Answer) (hi : lastIndex v ≤ k) :
    ‖value N s w p (finish N s k c w p (build N k (needed N (bits k c))) v) -
      Interp.decodeRow N s w p v‖ ≤ stepSize c/4 := by
  cases v with
  | empty =>
    have he : Series.val ⟨0,0,1⟩ = 0 := by apply Complex.ext <;> simp [Series.val]
    simp only [finish,value,he,Interp.decodeRow,sub_self,norm_zero]
    exact div_nonneg (small _) (by norm_num)
  | one j => exact termError hn s c hi w p
  | row r v q =>
    simp only [finish,value,sub_self,norm_zero]
    exact div_nonneg (small _) (by norm_num)

end Rectangles.Analysis.Digits.Fast.Single
