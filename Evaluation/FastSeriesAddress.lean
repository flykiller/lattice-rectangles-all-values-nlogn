import FastSeriesQuery
import FastSeriesRatio
namespace Rectangles.Analysis.Digits.Fast.Series
open Line Line.Fixed Safe Far
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N m d j n : ℕ}

theorem levelEq {f : Fraction} (h : 0 < f.den) :
    levelIndex f = Nat.log 2 ⌊Line.pivot (val f)⌋₊ := by
  have hd : (0:ℝ) < f.den := by exact_mod_cast h
  rw [levelIndex,← floorRatio _ _ h,Int.floor_toNat]
  congr 2
  push_cast
  simp only [Line.pivot,val,abs_div,abs_of_pos hd,← max_div_div_right hd.le,div_self hd.ne']

theorem cellEq {D : ℤ} (hd : 0 < D) (u : ℤ) (N a : ℕ) :
    cellIndex N a u D = addr N (Nodal.code (2^a) (Line.rad N) ((u:ℝ)/D)) := by
  have hx : (0:ℝ) < D := by exact_mod_cast hd
  have hr : 0 < (Short.radius N:ℝ) := by unfold Short.radius; positivity
  have hc : nearest (u*128*Short.radius N) (D*2^a) =
      Nodal.code (2^a) (Short.radius N) ((u:ℝ)/D) := by
    rw [nearestEq _ _ (by positivity),Nodal.code,mesh]
    congr 1
    push_cast
    field_simp
  rw [cellIndex,hc]
  rfl

theorem locateEq {f : Fraction} (h : 0 < f.den) (N k : ℕ) :
    let z := val f
    locate N f k = ⟨Nat.log 2 ⌊Line.pivot z⌋₊,
      addr N (Nodal.code (Line.scale z) (Line.rad N) z.re),
      addr N (Nodal.code (Line.scale z) (Line.rad N) z.im),k⟩ := by
  simp only [locate,cellEq h,levelEq h,Line.scale]
  rfl

end Rectangles.Analysis.Digits.Fast.Series
