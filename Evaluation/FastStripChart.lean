import FastChartCore
import FastStripSlope
namespace Rectangles.Analysis.Digits.Fast.Strip
open Line Line.Fixed Safe Far
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
variable {N s m l r : ℕ} {D : ℤ}



theorem intervalEq (a : ℤ) (hd : 0 < D) (hm : 0 < m) (N : ℕ) (L : ℤ) (u : VecZ) :
    let t := (a:ℝ)/D
    let x := centerZ t L u
    let y := reachZ (factorZ m) t (windowZ N m) u
    interval a D m (Short.radius N) L u = (⌈x-y⌉,⌊x+y⌋) := by
  intro t x y
  have hh : 0 < D*(m:ℤ) := by positivity
  have hD : (0:ℝ) < D := by exact_mod_cast hd
  have hr : (Short.radius N:ℝ) = growthR N := radEq N
  let b := L*(D*u.2-a*u.1)*m
  let g := (Short.radius N:ℤ)*normZ a D m u
  have he : x = (b:ℝ)/((D*(m:ℤ):ℤ):ℝ) := by
    unfold x centerZ t b
    push_cast
    field_simp
  have hg : y = (g:ℝ)/((D*(m:ℤ):ℤ):ℝ) := by
    unfold y reachZ t g
    rw [normEq a hd]
    unfold windowZ factorZ
    push_cast
    rw [hr]
    field_simp
    ring
  change (-((g-b)/(D*m)),(b+g)/(D*m)) = _
  rw [← floorRatio _ _ hh,← floorRatio _ _ hh,he,hg,Int.cast_sub,Int.cast_add,
    sub_div,add_div,← Int.ceil_neg,neg_sub]

theorem edges (a : ℤ) (hd : 0 < D) (hm : 0 < m) (N : ℕ) (L : ℤ) (u : VecZ) :
    let t := (a:ℝ)/D
    let x := centerZ t L u
    let y := reachZ (factorZ m) t (windowZ N m) u
    let I := interval a D m (Short.radius N) L u
    I.1 = cornerZ x y ∧ extent I = extentZ x y := by
  simp only [intervalEq a hd hm N L u,cornerZ,extent,extentZ,widthZ]
  exact ⟨True.intro, rfl⟩


theorem chartEq (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (s l r : ℕ) :
    chart N s m l r = tileChart N s m l r := by
  have h (z : ℤ) (u : VecZ) := edges (slopeNum N s m) (scalePos hm hk) hm N z u
  have hx := h l
  have hy := h (-(l:ℤ))
  have neg (t : ℝ) (u : VecZ) : centerZ t (-(l:ℝ)) u = -centerZ t l u := by
    simp only [centerZ,neg_mul]
  simp only [Int.cast_natCast,Int.cast_neg,neg,slopeEq hm hk] at hx hy
  simp only [chart,tileChart,basisEq hm hk,decodeZ,
    (hx _).1,(hx _).2,(hy _).1,(hy _).2]

end Rectangles.Analysis.Digits.Fast.Strip
