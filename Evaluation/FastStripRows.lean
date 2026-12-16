import FastIndexPath
import FastChartCore
import FastStripChart
import FastStripClip
namespace Rectangles.Analysis.Digits.Fast.Strip
open Line Line.Fixed Safe Far
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
variable {N s m l r : ℕ} {D : ℤ}

open Nodal Finset

theorem clippedEq (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (s l r : ℕ) (p : Path) :
    clipped N s m l r p = bounds p l r (middle N s m) (uniformPlan N m).H := by
  rw [clipped,limitsEq _ _ _ _ (scalePos hm hk) hm,slopeEq hm hk,
    show (Short.radius N:ℝ) = growthR N from radEq N]
  rfl

theorem flatEq (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (s l r : ℕ) :
    flat (chart N s m l r) = true ↔ flatTile N s m l r := by
  rw [flat,decide_eq_true_eq,chartEq hm hk]
  rfl

theorem tipsSpec (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (hlen : r-l ≤ 2*Line.rad N*m)
    (hf : flat (chart N s m l r) = true) :
    captures (rest N s m l r) 0 (tips N s m l r (chart N s m l r)) := by
  simp only [tips,chartEq hm hk,clippedEq hm hk]
  exact rowSpec hm hk hlen ((flatEq hm hk s l r).mp hf)

def slice (c : ChartZ) (j : ℤ) : Path :=
  ⟨c.o.1+c.s.b*j,c.o.2+c.k*j,c.s.a,c.j,c.s.A⟩

def selected (N s m l r : ℕ) (c : ChartZ) (p : VecZ) : Bool :=
  let I := clipped N s m l r (slice c p.2)
  decide (0 ≤ p.2 ∧ p.2 ≤ c.s.B ∧ I.1 ≤ p.1 ∧ p.1 ≤ I.2 ∧
    liftAt c p = quotient (slopeNum N s m * abscissa c p) (scale N m))

theorem selectedEq (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (s l r : ℕ) (c : ChartZ) (p : VecZ) :
    selected N s m l r c p = true ↔
      p ∈ gridBox c.s.A c.s.B ∧ (l:ℤ) < abscissa c p ∧ abscissa c p ≤ r ∧
      |middle N s m * abscissa c p - liftAt c p| < (uniformPlan N m).H ∧
      liftAt c p = round (middle N s m * abscissa c p) := by
  let y := slice c p.2
  have hx : coord y p.1 = abscissa c p := by simp only [y,slice,coord,abscissa,projZ]; ring
  have hy : heightAt y p.1 = liftAt c p := by simp only [y,slice,heightAt,liftAt,projZ]; ring
  have h := boundsEq y l r (middle N s m) (uniformPlan N m).H p.1
  rw [hx,hy,show y.last = c.s.A from rfl,← clippedEq hm hk] at h
  have hq : quotient (slopeNum N s m * abscissa c p) (scale N m) =
      round (middle N s m * abscissa c p) := by
    rw [quotientEq,Int.cast_mul,mul_div_right_comm,slopeEq hm hk]
  simp only [selected,decide_eq_true_eq,hq,gridBox,mem_product,mem_Icc]
  unfold covers y at h
  tauto

end Rectangles.Analysis.Digits.Fast.Strip
