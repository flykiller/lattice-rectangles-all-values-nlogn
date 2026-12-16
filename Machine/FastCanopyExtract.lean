import FastCanopyTable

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
namespace Coarse
open Panel
variable {g : ℕ} {I J R L' : α → ℕ}

open Line.ZTransform (shrink)

def value (N g i j : ℕ) (b : Bool) (r : ℕ) :=
  Panel.compute N (terms g) (Cook.panelBits g N)
    (weightsAt N (terms g) (Cook.panelBits g N)) b (node N (coarse N) i j) r

theorem rounded (N g i j : ℕ) (b : Bool) (r : ℕ) :
    value N g i j b r = shrink (2^Digits.extra N.sqrt)
      (∑ l ∈ range N.sqrt, word N g i j b r l) := by
  rw [value,Panel.compute,sumCode,Digits.combine]
  simp only [List.length_range]
  rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  rfl

theorem lookup (a : Tapes.Present W (table g))
    (hi : Num W.env I) (hj : Num W.env J) (hr : Num W.env R)
    (hu : ∀ x, I x < Panel.side (W.N x) (coarse (W.N x)))
    (hv : ∀ x, J x < Panel.cols (W.N x) (coarse (W.N x)))
    (hw : ∀ x, R x < terms g) (b : Bool) :
    Packed W layout (fun x ↦ record (W.N x) g (I x) (J x) b (R x)) := by
  have he := Mesh.read (E:=twin) (z:=default) (f:=fun x ↦ entry (W.N x) g)
    a hi hj hr hu hv hw
  cases b
  · exact he.split.1
  · exact he.split.2

theorem read (h : Cook.Inputs W) (a : Tapes.Present W (table g))
    (hi : Num W.env I) (hj : Num W.env J) (hr : Num W.env R)
    (hu : ∀ x, I x < Panel.side (W.N x) (coarse (W.N x)))
    (hv : ∀ x, J x < Panel.cols (W.N x) (coarse (W.N x)))
    (hw : ∀ x, R x < terms g) (b : Bool) :
    V W.env (fun x ↦ value (W.N x) g (I x) (J x) b (R x)) := by
  have he := lookup a hi hj hr hu hv hw b
  have hs := Bins.Sum.fetch (n:=fun x ↦ (W.N x).sqrt)
    (f:=fun x ↦ word (W.N x) g (I x) (J x) b (R x)) he.split.2
  exact (hs.shrink (Scale.unitOfExtra h.root).val).eq (fun x ↦ (rounded ..).symm)

end Coarse
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
