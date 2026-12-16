import FastPanelQueryWire
import FastStorePoints

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

open CyclicRow.Ram.Flow.Cells CyclicRow.Ram.Flow.Cells.Calc CyclicRow.Ram.Flow.Cells.Setup
open CyclicRow.Ram.Flow.Cells.World
variable {α β : Type} {W : World α} {U : World β} {q : β → α}
variable {u v : α → Digits.Code} {f : α → VecZ} {m n h p t r' y : α → ℕ}
variable {g B H : ℕ} {a : α → Cache}

open RegularCount Tensor
open CyclicRow

theorem packedValue {v : Digits.Code} (hx : Tracked H v x) (hb : v.bound ≤ 2^k) :
    Bounded (H+k+3) (v.eval H) := by
  have hc : Cap (Tracked.ideal H v x).bound k := hb
  have hf := (Width.outOf hx.good hc (w := H+k) (B:=H) le_rfl).2.2
  simp only [Tracked.ideal,le_refl,ite_true] at hf
  exact Width.vector hf le_rfl

theorem bankBound {A : ℕ → ℕ} (ht : BSize.Linear A) :
    BSize.Family Codec.points (fun N ↦ makeBank N (A N)) := by
  have hu := ht.add (BSize.Linear.fixed 3)
  have hc : LogWidth (fun N ↦ 2*N+1) :=
    ((LogWidth.fixed 2).mul BSize.identity).add (LogWidth.fixed 1)
  have hm : BSize.Family Codec.vecList (fun N ↦ (makeBank N (A N)).magnitudes) := by
    apply BSize.vecListBound hu hc
    · intro N _
      simp only [makeBank,Single.makeColumn,Array.size_ofFn]
    intro N hn i hi
    simp only [makeBank,Single.columnEq _ _ _ hi]
    have h := Ladder.correct (radialGood' (by omega : 2 ≤ N)) (radial N) i
    exact packedValue (k := 0) (Tracked.ofGood h _) le_rfl
  have hr : BSize.Family Codec.vecList (fun N ↦ (makeBank N (A N)).rotations) := by
    apply BSize.vecListBound hu (show LogWidth grid from LogWidth.denominatorSize)
    · intro N _
      simp only [makeBank,Single.makeColumn,Array.size_ofFn]
    intro N hn i hi
    simp only [makeBank,Single.columnEq _ _ _ hi]
    exact packedValue (k := 0) (Tracked.ofGood (goodPhase (gridAll N).1 i) _) le_rfl
  exact hm.pair hr

end Rectangles.Analysis.Digits.Fast.Panel
