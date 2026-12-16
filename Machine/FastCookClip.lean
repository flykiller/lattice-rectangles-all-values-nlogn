import FastCookTotals

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Cook
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
open Safe WindowDigits
namespace Weights
variable {b : ℕ → ℕ} {B I J : α → ℕ} {H : ℕ}

theorem clipSize (N B : ℕ) : (WindowDigits.clipped N B).size = N.sqrt := Array.size_ofFn

theorem clipSpace (b : ℕ → ℕ) (N : ℕ) (_hn : 2^32 ≤ N) :
    (WindowDigits.clipped N (b N)).size ≤ 1*N := by
  rw [clipSize,one_mul]
  exact Nat.sqrt_le_self _

theorem clippedBound (hb : BSize.Linear b) : Tapes.Bound (result b) := by
  apply scalarBound hb (clipSpace b)
  intro N _ i hi
  rw [clipSize] at hi
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (clipBound (b N) hi)
  rwa [abs_of_nonneg hl]

theorem normalize (h : Params W b) (d : Tapes.Present W (whole b))
    (a : Tapes.Present W (totals b)) (hi : Num W.env I) (ht : ∀ x, I x < (W.N x).sqrt) :
    Z W.env (fun x ↦ (WindowDigits.clipped (W.N x) (b (W.N x))).getD (I x) 0) := by
  have t := totalAt h a
  have v := diagonal h d hi ht
  have u := (Scale.unitOfLinear h.bits h.width).val
  apply (zmax (Z.const 0) (zmin u ((v.mul u).round t))).eq
  intro x
  rw [clipEq _ (ht x)]
  simp [WindowDigits.build,Array.getD_eq_getD_getElem?,ht x,scaleAt]

theorem makeResult (h : Params W b) (d : Tapes.Present W (whole b))
    (a : Tapes.Present W (totals b)) : Tapes.Makes W (result b) := by
  apply scalarWrite (h.root.eq (fun x => (clipSize ..).symm)) (clipSpace b)
  intro β U q i v hi hl
  exact normalize (h.extend v) (d.extend v) (a.extend v) hi (fun y ↦ (hl y).trans_eq (clipSize ..))

def prepared (b : ℕ → ℕ) := (data b).both ((totals b).both (result b))

theorem preparedBound (h : BSize.Linear b) : Tapes.Bound (prepared b) :=
  (dataBound h).both ((sumsBound h).both (clippedBound h))

theorem prepare (h : Params W b) : Tapes.Makes W (prepared b) := by
  apply (makeData h).join (dataBound h.width).measured
  intro β U q v d
  have a := (Tapes.Present.split d).2
  apply (makeSums (h.extend v) a).join (sumsBound h.width).measured
  intro γ V r w t
  exact makeResult ((h.extend v).extend w) (a.extend w) t

theorem fetch (a : Tapes.Present W (prepared b)) (hi : Num W.env I) :
    Z W.env (fun x ↦ (WindowDigits.clipped (W.N x) (b (W.N x))).getD (I x) 0) :=
  scalarRead (Tapes.Present.split (Tapes.Present.split a).2).2 hi

end Weights
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
