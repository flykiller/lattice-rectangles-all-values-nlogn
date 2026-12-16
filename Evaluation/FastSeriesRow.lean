import FastSeriesRead
namespace Rectangles.Analysis.Digits.Fast.Series
open Line Line.Fixed Safe Far
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N m d j n : ℕ}


open Line.ZTransform

-- The regular part and the interpolation of the fetched vectors are still exact here.
noncomputable def rowValue (N : ℕ) (x : ℤ) (m : ℕ) (r : Row) (w p : Bool) (b : ℕ) :=
  let a := Nodal.α N ((x:ℝ)/m) r
  let β := Nodal.β N ((x:ℝ)/m) r
  let c := wt N p r.start
  let e := Line.slope N p r
  let part := fun d => value N d b β c e (run N x m r p d b (model N d)).data
  smooth w 0 * part 2 + deriv (smooth w) 0 * part 1 + Nodal.arrayReg N w a β c e r.last

theorem joinError (w : Bool) (u v U V t : ℂ) {ε : ℝ} (hu : ‖u-U‖ ≤ ε) (hv : ‖v-V‖ ≤ ε) :
    ‖(smooth w 0*u + deriv (smooth w) 0*v + t) -
      (smooth w 0*U + deriv (smooth w) 0*V + t)‖ ≤ 24*ε := by
  rw [add_sub_add_right_eq_sub,add_sub_add_comm,← mul_sub,← mul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,show (24:ℝ) = 8+16 by norm_num,add_mul]
  exact add_le_add (mul_le_mul (smoothBound w (by norm_num)) hu (norm_nonneg _) (by norm_num))
    (mul_le_mul (derivBound w) hv (norm_nonneg _) (by norm_num))

theorem rowError (hfast : 2^32 ≤ N) (x : ℤ) (hm : 0 < m) {r : Row}
    (h : Nodal.good N ((x:ℝ)/m) r) (w p : Bool) (b : ℕ) :
    ‖rowValue N x m r w p b - ∑ i ∈ Line.support r, Nodal.targetRow N ((x:ℝ)/m) w p i‖ ≤
      24*stepSize b + (Line.support r).card * (Nodal.tolerance N ((x:ℝ)/m) / N.sqrt) := by
  have hN : 2 ≤ N := by omega
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Nodal.rowRead N ((x:ℝ)/m) w p r) _).trans
    (add_le_add ?_ (Nodal.rowBound hfast w p h))
  unfold rowValue Nodal.rowRead Nodal.lookup
  dsimp only
  rw [Nodal.arrayRegEq _ _ _ _ _ (Nodal.shiftBound hN h).2.2]
  exact joinError w _ _ _ _ _ (resultError hN x hm h p (by decide : 2 ≤ 2) b)
    (resultError hN x hm h p (by decide : 1 ≤ 2) b)

end Rectangles.Analysis.Digits.Fast.Series
