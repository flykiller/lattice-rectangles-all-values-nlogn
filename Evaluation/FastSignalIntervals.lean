import FastRadialRoute
import FastPanelProgram

namespace Rectangles.Analysis.Digits.Fast.Signal
open Line Line.Fixed Safe Finset Far
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ RadialNode.nodes

theorem prepared (hn : 2^32 ≤ N) :
    RadialNode.prepare N =
      SignedRadii.Rectangles.Analysis.Digits.Fast.Direct.setup N (Direct.bits N) (RadialNode.nodes N) := by
  simp only [RadialNode.prepare,RadialNode.four,
    WithRadialTable.Rectangles.Analysis.Digits.Fast.Radial.setupEq hn]
  rfl

noncomputable def allowance (N s : ℕ) := 8 * wideTol N s + stepSize (coeffBits N)

theorem allowancePos (N s : ℕ) : 0 ≤ allowance N s := by
  have := widePos N s
  unfold allowance stepSize
  positivity

theorem intervalError (hn : 2^32 ≤ N) (hs : s < grid N) (hl : 1 ≤ l) (hr : r ≤ N.sqrt)
    (w p : Bool) :
    let a := Direct.query (RadialNode.prepare N) s l r w p
    0 < a.den ∧ ‖Series.val a - sums (balanced N) (targetRow N s w p) l r‖ ≤ allowance N s := by
  dsimp only [Direct.query,Direct.checked]
  split
  · refine ⟨(Direct.normalize _).1,?_⟩
    rw [(Direct.normalize _).2,prepared hn,
      SignedRadii.Rectangles.Analysis.Digits.Fast.Direct.selectEq]
    exact SignedRadii.Rectangles.Analysis.Digits.Fast.Direct.querySpec hn
      (RadialNode.nodesValid hn) w p s l r hs hr
  · next h =>
    have hz : Series.val ⟨0,0,1⟩ = 0 := by simp [Series.val,Complex.ext_iff]
    refine ⟨Int.zero_lt_one,?_⟩
    rw [hz,Safe.sums,Tree.exactInterval _ _ hl,Icc_eq_empty_of_lt (by omega : r < l),
      sum_empty,sub_zero,norm_zero]
    exact allowancePos _ _

end Rectangles.Analysis.Digits.Fast.Signal
