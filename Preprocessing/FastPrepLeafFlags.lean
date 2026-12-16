import FastPrepLeafTags

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 158000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Leaves
open Nodal (orders)
variable {l : ℕ} {a' i' j' k' : α → ℕ} {P' : α → LeafKey}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ WidthProof.factor
  LeafBank.values LeafBank.stored LeafBank.material LeafBank.expCode LeafBank.scaleDepth

def flags (W : World α) (P : α → LeafKey) (x : α) := Short.prefixes (W.N x) (P x)

theorem scan (N : ℕ) (u : LeafKey) :
    Short.prefixes N u = Line.scan Tips.empty (Short.update N u) (Short.width N) := by
  suffices ∀ m : ℕ, (List.range m).foldl (fun (t : Array Tips) j ↦
      t.push (Short.update N u j (t.getD j .empty))) #[.empty] =
      Line.scan Tips.empty (Short.update N u) m from this _
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,Line.scan]

theorem flagSize (N : ℕ) (u : LeafKey) :
    (Short.prefixes N u).size = Short.width N+1 := by rw [scan,Line.scanSize]

theorem flagBound (W : World α) (P : α → LeafKey) :
    Frame.SmallItems W Codec.tips (flags W P) := by
  have hw := (LogWidth.fixed 100).mul ((LogWidth.fixed 1).add BSize.leafSize)
  obtain ⟨D,d⟩ := hw
  apply Frame.SmallItems.ofGet (z := .empty)
  refine ⟨D,?_⟩
  intro x hx i hi
  rw [flags,flagSize] at hi
  have h : i ≤ leafM (W.N x) := Nat.le_of_lt_succ hi
  have he : flags W P x = tipsTable (W.N x) (P x) := by
    simpa only [flags,LeafBank.stored,LeafBank.leaf] using LeafPath.savedTips (W.N x) false (P x)
  rw [he,tipsTable,Line.scanEq Tips.empty (tipsStepAt (W.N x) (P x)) (tipsAt (W.N x) (P x))
    rfl (fun _ ↦ rfl) h]
  apply Enclosed.width
  apply (BSize.tipWords _ (BSize.tipFit (P := P x) h)).up
  exact le_trans (by dsimp only [BSize.tipsCost]; omega) (d _ hx)

theorem firstFlags (W : World α) (P : α → LeafKey) :
    Frame.Writer W (fun x ↦ Codec.tips.pack ((flags W P x).getD 0 .empty)) (fun _ ↦ 1) := by
  have ht := fields (Codec.tips.const W .empty)
  apply ht.writer.eq
  intro x
  rw [flags,scan,Frame.scanZero]

theorem flagStream (g : Data W P') :
    Frame.Stream W Codec.tips .empty (flags W P') (fun _ ↦ 1) := by
  refine ⟨((side g.toGrid).add (Num.const 1)).eq (fun x ↦ (flagSize _ _).symm),
    flagBound W P',firstFlags W P',?_⟩
  intro β U q i v hi hl prev
  apply (update (g.extend v) prev hi).writer.eq
  intro y
  have h := hl y
  rw [flags,flagSize] at h
  rw [v.size]
  simp only [flags,scan,Frame.scanNext _ _ (Nat.le_of_lt_succ h)]

theorem flagWriter (g : Data W P') :
    Frame.Writer W (fun x ↦ (Codec.tips.array .empty).pack (Short.prefixes (W.N x) (P' x)))
      (fun x ↦ 5*(Short.width (W.N x)+1)+1) := by
  apply ((flagStream g).writer fixedTips).bound
  intro x _
  rw [flags,flagSize]

end Leaves
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
