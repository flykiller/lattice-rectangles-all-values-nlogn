import FastPanelAverage

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

noncomputable section

def slope (N : ℕ) := Real.sin (15/16 * Analysis.angle N)

theorem undotted (hn : 0 < N) (x : ℂ) :
    value N false x = Window.W (slope N) (Analysis.order N) x := by
  simp [Window.W,orderEq N hn,value,avg,weights,slope,factor]

theorem dotted (hn : 0 < N) (x : ℂ) :
    value N true x = Window.dotW (slope N) (Analysis.order N) x := by
  simp only [Window.dotW,orderEq N hn,value,avg,weights,slope,factor,ite_true]
  apply sum_congr rfl
  intro i _
  ring

theorem series (hn : 0 < N) (hc : ‖c‖ ≤ 1) (hx : ‖x‖ ≤ 1) (d : ℕ) :
    ‖Window.W (slope N) (Analysis.order N) x - evaluate d (coeff N false c) (x-c)‖ ≤
      (N.sqrt * ‖x-c‖)^d ∧
    ‖Window.dotW (slope N) (Analysis.order N) x - evaluate d (coeff N true c) (x-c)‖ ≤
      N.sqrt * (N.sqrt * ‖x-c‖)^d := by
  rw [← undotted hn,← dotted hn]
  constructor
  · simpa only [factor,Bool.false_eq_true,ite_false,Nat.cast_one,one_mul] using
      coarseError hn false hc hx d
  · exact coarseError hn true hc hx d

end

end Rectangles.Analysis.Digits.Fast.Panel
