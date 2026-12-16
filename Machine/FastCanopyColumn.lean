import FastCanopyTotals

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
namespace Canopy
open Ledger Ledger.Strand Safe
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}

namespace Column
open Line.ZTransform (load)
variable {A : α → Array VecZ}

theorem one {z : α → VecZ} (h : V W.env z) :
    Issued W (fun x ↦ Codec.vec.pack (z x)) (fun _ ↦ 1) :=
  ⟨(Fields.vector h).writer.emit,
    (Issued.vec (W:=W) (z:=z) ⟨scalar h.re,scalar h.im⟩).small⟩

theorem restore {a : Array VecZ} (h : a.size = m) :
    (Array.ofFn fun i : Fin m ↦ load a i.val) = a := by
  subst m
  simpa only [load,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem (Fin.isLt _),
    Option.getD_some] using (Array.ofFn_getElem (xs:=a))

theorem write (hn : Num W.env n) (hs : ∀ x, (A x).size = n x)
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y < n (q y)) → V U.env (fun y ↦ load (A (q y)) (i y))) :
    Issued W (fun x ↦ Codec.vecList.pack (A x)) (fun x ↦ 4*n x+1) := by
  have ht := Issued.tabulate (E:=Codec.vec) (f:=fun x (i : Fin (n x)) ↦ load (A x) i.val)
    (t:=fun _ ↦ 1) FixedWidth.vec.measured hn (fun v hi hl ↦ one (step v hi hl))
  exact ht.eq (fun x ↦ by rw [restore (hs x)];rfl)

end Column
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
