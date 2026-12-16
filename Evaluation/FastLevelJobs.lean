import FastJobCore
import FastLevelRow
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
open Series (Counted)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s b k d j : ℕ} {w p : Bool}

variable {m : ℕ}


theorem makeRowEq (x y : ℤ) (hy : 0 < y) (a b c : ℕ) :
    makeRow x y a b c = extract ((x:ℝ)/y) a b c := by
  simp only [makeRow,extract,Line.tag,nearestEq _ _ hy,Int.cast_mul,Int.cast_natCast,div_mul_eq_mul_div]





noncomputable def ideal (f : ℕ → ℂ) (g : Row → ℂ) : Job → ℂ
  | .empty => 0
  | .one i => f i
  | .row r => g r

theorem jobEq (f : ℕ → ℂ) (g : Row → ℂ) (x y : ℤ) (hy : 0 < y) (t : Tips) :
    ideal f g (job x y t) = Nodal.readTips f g ((x:ℝ)/y) t := by
  cases t <;> simp only [job,ideal,Nodal.readTips,makeRowEq x y hy]

theorem onGridEq (N s : ℕ) (f : ℕ → ℂ) (g : Row → ℂ) (t : Tips) :
    ideal f g (onGrid N s t) = Nodal.readTips f g (Nodal.angle N (Line.angle N s)) t := by
  have hp : (0:ℤ) < denominator N := by unfold denominator; positivity
  rw [onGrid,jobEq _ _ _ _ hp,Int.cast_natCast,Int.cast_natCast]
  rfl

theorem inCellEq (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (s : ℕ)
    (f : ℕ → ℂ) (g : Row → ℂ) (t : Tips) :
    ideal f g (inCell N s m t) = Nodal.readTips f g (middle N s m) t := by
  rw [inCell,jobEq _ _ _ _ (Strip.scalePos hm hk),Strip.slopeEq hm hk]



end Rectangles.Analysis.Digits.Fast.Level
