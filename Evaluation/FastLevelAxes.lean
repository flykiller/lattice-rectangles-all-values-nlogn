import FastBlockCore
import FastFieldCore
import FastLevelIndices
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
open Series (Counted)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s b k d j : ℕ} {w p : Bool}


def axisCap (q d : ℕ) := 2*(q*(q*3))+d*(d*(d*3))

theorem axisCost (q d : ℕ) (h : Nodal.Address) (u : Box.Block) (a : ℕ) :
    (takeAxis q d h u a).reads ≤ axisCap q d := by
  apply Nat.add_le_add
  · apply tabulateBound
    intro e _
    exact triangleCost q _ (fun _ _ => Nat.le_refl 3)
  · exact pyramidCost d _ (fun _ _ _ => Nat.le_refl 3)

theorem poleSlot (q m : ℕ) (h : Nodal.Address) (u : Box.Block) (a : Fin 3) (e : Fin 2)
    {i j : ℕ} (hi : i < q) (hj : j < i+1) (b : ℕ) :
    unpack b (poleAt (collectAxes q m h u).data a.val e.val i j) =
      Nodal.cachedInterval h ((Box.restore b u).sums.getD (singRow q m a.val e.val i j) #[]) := by
  simp only [poleAt,collectAxes,tabulateEq _ _ a.isLt,takeAxis,tabulateEq _ _ e.isLt,
    triangleEq _ hi hj,readEndsEq]

theorem regularSlot (q m : ℕ) (h : Nodal.Address) (u : Box.Block) (a : Fin 3)
    {i j r : ℕ} (hi : i < m) (hj : j < i+1) (hr : r < j+1) (b : ℕ) :
    unpack b (regularAt (collectAxes q m h u).data a.val i j r) =
      Nodal.cachedInterval h ((Box.restore b u).sums.getD (regRow q m a.val i j r) #[]) := by
  simp only [regularAt,collectAxes,tabulateEq _ _ a.isLt,takeAxis,pyramidEq _ hi hj hr,readEndsEq]

open Build
theorem poleField (h : Nodal.Address) (u : Box.Block) (a : Fin 3) (e : Fin 2)
    {i j : ℕ} (hi : i < Q) (hj : j < i+1) (b : ℕ) :
    unpack b (poleAt (collectAxes Q D h u).data a.val e.val i j) =
      readField Q D (Box.restore b u) h a (.inl (singIndex e i j)) := by
  rw [poleSlot Q D h u a e hi hj,singRowEq a e hi hj]
  rfl

theorem regularField (h : Nodal.Address) (u : Box.Block) (a : Fin 3)
    {i j r : ℕ} (hi : i < D) (hj : j < i+1) (hr : r < j+1) (b : ℕ) :
    unpack b (regularAt (collectAxes Q D h u).data a.val i j r) =
      readField Q D (Box.restore b u) h a (.inr (regIndex i j r)) := by
  rw [regularSlot Q D h u a hi hj hr,regRowEq a hi hj hr]
  rfl

end Rectangles.Analysis.Digits.Fast.Level
