import FastLevelAxes
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
open Series (Counted)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s b k d j : ℕ} {w p : Bool}

open Build Finset Polynomial
noncomputable def poleSum (b : ℕ) (v : Array AxisData) (a : Fin 3)
    (x y z : ℂ) (e : Fin 2) :=
  (z^(e.val+1))⁻¹ * ∑ i ∈ range Q, (Nodal.inversePoly (e.val+1)).coeff i *
    ∑ j ∈ range (i+1), (x^j*y^(i-j)*i.choose j) * unpack b (poleAt v a.val e.val i j)

theorem poleSumEq (b : ℕ) (h : Nodal.Address) (u : Box.Block) (a : Fin 3)
    (x y z : ℂ) (e : Fin 2) :
    poleSum b (collectAxes Q D h u).data a x y z e =
      evalSing (Box.restore b u) h a x y z e := by
  unfold poleSum evalSing
  refine congrArg (_ * ·) (sum_congr rfl fun i hi => ?_)
  refine congrArg (_ * ·) (sum_congr rfl fun j hj => ?_)
  rw [poleField h u a e (mem_range.mp hi) (mem_range.mp hj)]

noncomputable def regularSum (b : ℕ) (v : Array AxisData) (a : Fin 3)
    (x y z : ℂ) (P : ℂ[X]) :=
  ∑ i ∈ range D, P.coeff i * (z^i * ∑ j ∈ range (i+1), (i.choose j:ℂ) *
    ∑ r ∈ range (j+1), (x^r*y^(j-r)*j.choose r) * unpack b (regularAt v a.val i j r))

theorem regularSumEq (b : ℕ) (h : Nodal.Address) (u : Box.Block)
    (a : Fin 3) (x y z : ℂ) (P : ℂ[X]) :
    regularSum b (collectAxes Q D h u).data a x y z P =
      evalReg (Box.restore b u) h a x y z P := by
  unfold regularSum evalReg
  refine sum_congr rfl fun i hi => ?_
  refine congrArg (_ * ·) (congrArg (_ * ·) (sum_congr rfl fun j hj => ?_))
  refine congrArg (_ * ·) (sum_congr rfl fun r hr => ?_)
  rw [regularField h u a (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hr)]

noncomputable def jointSum (b : ℕ) (v : Array AxisData) (c : Fin 3 → ℂ)
    (w : Bool) (R : ℝ) (x y z : ℂ) :=
  ∑ a, c a * (smooth w 0 * poleSum b v a x y z 1 +
    deriv (smooth w) 0 * poleSum b v a x y z 0 +
    regularSum b v a x y z (Nodal.regular w R))

theorem jointSumEq (b : ℕ) (h : Nodal.Address) (u : Box.Block) (c : Fin 3 → ℂ)
    (w : Bool) (R : ℝ) (x y z : ℂ) :
    jointSum b (collectAxes Q D h u).data c w R x y z =
      Build.evaluate (Box.restore b u) h c w R x y z := by
  simp only [jointSum,Build.evaluate,poleSumEq,regularSumEq]

end Rectangles.Analysis.Digits.Fast.Level
