import FastLedgerIssued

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
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
open Line.ZTransform
namespace Strand
open Spectrum
variable {S : α → Spec}

theorem vectorMeasure : Measured Codec.vecList := Measured.array FixedWidth.vec.measured 0

theorem vectorWords (A : Array VecZ) : (Codec.vecList.pack A).length = 3*A.size+1 := by
  change (Codec.vec.arrayWords _).length = _
  rw [FixedWidth.vec.length];omega

theorem slowWrite {A : α → Array VecZ} (hn : Num W.env n) (hs : ∀ x, (A x).size = n x)
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y < n (q y)) →
      V (SeriesWork.env U) (fun y ↦ load (A (q y)) (i y))) :
    Issued W (fun x ↦ Codec.vecList.pack (A x))
      (fun x ↦ (precision (W.N x)+3)*n x+1) := by
  refine ⟨?_,Estimate.pack hn hs step⟩
  have hw : Writer W (fun x ↦ Codec.vecList.pack (A x))
      (fun x ↦ (precision (W.N x)+3)*(A x).size+1) := by
    refine Writer.each (deflt:=0) (t:=fun x ↦ precision (W.N x)) (A:=A) FixedWidth.vec
      (hn.eq fun x ↦ (hs x).symm) ?_
    intro β U q i v hi hl
    have hu := step v hi (fun y ↦ (hl y).trans_eq (hs _))
    exact (Values.vector hu).writer.bound (fun y _ ↦ by rw [v.size])
  exact hw.emit.bound (fun x _ ↦ by rw [hs])

theorem phaseTable {f : α → ℕ → ℕ} (hn : Num W.env n) (hp : Num W.env p)
    (hpos : ∀ x, 0 < p x) (hb : UnitAt W t)
    (hf : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → Num U.env (fun y ↦ f (q y) (i y))) :
    Issued W (fun x ↦ Codec.vecList.pack (Array.ofFn fun i : Fin (n x) ↦
      (Digits.phase (p x) (f x i.val)).eval (t x)))
      (fun x ↦ (precision (W.N x)+3)*n x+1) := by
  refine slowWrite hn (fun _ ↦ Array.size_ofFn) ?_
  intro β U q i v hi hl
  have z := SeriesWork.phase (number (v.number hp)) (number (hf v hi)) (fun y ↦ hpos (q y))
  exact (z.approx (number (v.number hb.num)) (hb.extend v).short).eq
    (by intro y; rw [ZTransform.loadFn _ (hl y)])

end Strand
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
