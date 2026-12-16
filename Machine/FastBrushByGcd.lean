import FastBrushRoute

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
namespace Brush
open Ledger Ledger.Strand Safe
open Poles Finset Spread Spread.TwoPass
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Third
open Line.ZTransform (load)
variable {I J R : α → ℕ}

def entry (N i : ℕ) : VecZ :=
  if ok N i then portion (tailsAt N) (pair N i) else 0
def grouped := Route.tape side count bucket entry

theorem measureBins : Measured grouped := Route.measured

theorem spaceBins : Tapes.LinearSpace grouped := Route.space (C:=2) (fun N _ ↦ sideBound N)

theorem exactSum (hn : 2^32 ≤ N) (hj : j < side N) :
    Canopy.VectorBins.value (count N) (bucket N) (entry N) j =
      load (groupScan N.sqrt (weightData N)).data j := by
  rw [(groupSpec N.sqrt (weightData N)).2.2 _ hj,sum_filter,← reindex hn]
  apply sum_congr rfl
  intro i _
  unfold bucket entry
  by_cases ho : ok N i <;> by_cases he : poleGcd (pair N i) = j <;> simp only [ho,he,ite_true,ite_false,tailsAt]

theorem term (h : Cook.Inputs W) (u : Tapes.Present W tail) (g : Tapes.Present W gcdTape)
    (hi : Num W.env I) (hl : ∀ x, I x < count (W.N x)) :
    Num W.env (fun x ↦ bucket (W.N x) (I x)) ∧ V W.env (fun x ↦ entry (W.N x) (I x)) := by
  have ha := hi.div (sizeNum h)
  have hb := hi.mod (sizeNum h)
  have hw := read h u ha (fun x ↦ (limits (h.large _) (hl x)).1)
  have hg := fetch g hi hl
  have hn := (ha.sub hb).mul hg
  have hd := ((Num.const 2).mul (ha.pow 2)).mul (ha.add hb)
  have hv : V W.env (fun x ↦ portion (tailsAt (W.N x)) (pair (W.N x) (I x))) :=
    ⟨(hw.mul hn.val).div hd.val,Z.const 0⟩
  have hf := (Terms.Flag.lt (Num.const 0) hb).both (Terms.Flag.lt hb ha)
  exact ⟨hg,V.select hf.val hv (V.const 0)⟩

theorem totalBins (h : Cook.Inputs W) (u : Tapes.Present W tail) (g : Tapes.Present W gcdTape) :
    Issued.Total W grouped := by
  refine Route.run (C:=49) (sizeNum h) (countNum h)
    (fun x _ hl ↦ located (h.large x) hl) ?_ ?_
  · intro N _
    have := sideBound N
    have := countBound N
    have := Nat.le_mul_of_pos_right N (precisionPos N)
    omega
  · intro β U q i v hi hl
    exact term (h.extend v) (u.extend v) (g.extend v) hi (fun y ↦ by rw [v.size];exact hl y)

theorem loadBins (h : Cook.Inputs W) (u : Tapes.Present W grouped) (hi : Num W.env I)
    (hl : ∀ x, I x < side (W.N x)) :
    V W.env (fun x ↦ load (groupScan (W.N x).sqrt (weightData (W.N x))).data (I x)) :=
  (Route.get (s:=side) (r:=count) (a':=bucket) (f:=entry) u hi hl).eq
    (fun x ↦ exactSum (h.large x) (hl x))

end Third
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
