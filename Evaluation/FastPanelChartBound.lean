import FastPanelEnvelope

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

open RegularCount

theorem sideWidth : LogWidth (fun N ↦ side N (fine N)) := by
  have hh := (LogWidth.fixed (siteFactor 0)).mul (BSize.identity.add (LogWidth.fixed 1))
  refine hh.ofBound (fun N _ ↦ ?_)
  have hf := fineBound N 0
  rw [pow_zero,mul_one] at hf
  exact (Nat.le_mul_of_pos_right _ (colsPos _ _)).trans hf

theorem colsWidth : LogWidth (fun N ↦ cols N (fine N)) := by
  have hh := (LogWidth.fixed (siteFactor 0)).mul (BSize.identity.add (LogWidth.fixed 1))
  refine hh.ofBound (fun N _ ↦ ?_)
  have hf := fineBound N 0
  rw [pow_zero,mul_one] at hf
  exact (Nat.le_mul_of_pos_left _ (sidePos _ _)).trans hf

theorem wordAt (hn : 2^32 ≤ N) (hi : i < side N (fine N)) (hj : j < cols N (fine N))
    (k : ℕ) (b : Bool) (g H : ℕ) :
    Bounded (H+(3*terms g+2)*precision N+3)
      ((moveCode N g (coarseScale N g H) (build N (terms g) (coarseScale N g H))
        i j b k).eval H) :=
  packedValue (moveAccurate hn hi hj b k H le_rfl)
    ((moveBound _ _ _ _ _ _ _ _).trans (rangeBit _ _))

theorem chartWidth (g : ℕ) {A : ℕ → ℕ} (ht : BSize.Linear A) :
    BSize.Family chart (fun N ↦ layer N g (A N)) := by
  have h := (ht.add (BSize.Linear.bit.mul (3*terms g+2))).add (BSize.Linear.fixed 3)
  have hc := h.power.add (LogWidth.fixed 2)
  have hv := (hc.add hc).add (LogWidth.fixed 1)
  have hu := BSize.cost (LogWidth.fixed (shorter g)) hv
  refine ⟨_,BSize.cost sideWidth (BSize.cost colsWidth hu),?_⟩
  intro N hn
  simp only [layer,refineGrid,write,chart,rows,coefficients,Codec.array]
  apply Enclosed.tab (d := rows) _ le_rfl
  intro i
  apply Enclosed.tab (d := coefficients) _ le_rfl
  intro j
  apply Enclosed.tab (d := pairCode) _ le_rfl
  intro k
  exact (BSize.vecWord (wordAt hn i.isLt j.isLt k.val false g (A N))).joined
    (BSize.vecWord (wordAt hn i.isLt j.isLt k.val true g (A N)))

theorem family (g : ℕ) {A : ℕ → ℕ} (ht : BSize.Linear A) :
    BSize.Family layout (fun N ↦ prepare N g (A N)) :=
  (bankBound ht).pair (chartWidth g ht)

end Rectangles.Analysis.Digits.Fast.Panel
