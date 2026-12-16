import FastCanopyItem
import FastLedgerBinsSum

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

def column (N g i j : ℕ) (b : Bool) (r : ℕ) :=
  Array.ofFn fun l : Fin N.sqrt ↦ word N g i j b r l.val

def record (N g i j : ℕ) (b : Bool) (r : ℕ) :=
  (column N g i j b r,Bins.Sum.data N.sqrt (word N g i j b r))

def layout := Codec.vecList.pair Bins.Sum.code
def time (N : ℕ) := ((precision N+3)*N.sqrt+1) + Bins.Sum.time N.sqrt + 1

theorem measure : Measured layout := Measured.pair Bins.Sum.measure _

theorem words (N g i j : ℕ) (b : Bool) (r : ℕ) :
    (layout.pack (record N g i j b r)).length = 3*N.sqrt+13 := by
  rw [record,layout,Codec.pairLength,Strand.vectorWords,column,Array.size_ofFn,Bins.Sum.length]

theorem make (h : Cook.Inputs W) (a : Tapes.Present W (Cook.window g))
    (hi : Num W.env I) (hj : Num W.env J) (hr : Num W.env R)
    (hu : ∀ x, R x < terms g) (b : Bool) :
    Issued W (fun x ↦ Codec.vecList.pack (column (W.N x) g (I x) (J x) b (R x)))
      (fun x ↦ (precision (W.N x)+3)*(W.N x).sqrt+1) := by
  refine Issued.tabulate (E:=Codec.vec)
    (f:=fun x (l : Fin (W.N x).sqrt) ↦ word (W.N x) g (I x) (J x) b (R x) l.val)
    (t:=fun x ↦ precision (W.N x)) FixedWidth.vec.measured h.root ?_
  intro β U q l v hl _
  have z := Issued.vec (item (h.extend v) (a.extend v) (v.number hi) (v.number hj)
    (v.number hr) hl (fun y ↦ hu (q y)) b)
  rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at z
  exact z

theorem issue (h : Cook.Inputs W) (a : Tapes.Present W (Cook.window g))
    (hi : Num W.env I) (hj : Num W.env J) (hr : Num W.env R)
    (hu : ∀ x, R x < terms g) (b : Bool) :
    Issued W (fun x ↦ layout.pack (record (W.N x) g (I x) (J x) b (R x)))
      (fun x ↦ time (W.N x)) := by
  let f := fun x ↦ word (W.N x) g (I x) (J x) b (R x)
  refine Issued.next (F:=Codec.vecList)
    (f:=fun x ↦ column (W.N x) g (I x) (J x) b (R x))
    (ys:=fun x ↦ Bins.Sum.code.pack (Bins.Sum.data (W.N x).sqrt (f x)))
    (r:=fun x ↦ Bins.Sum.time (W.N x).sqrt)
    (make h a hi hj hr hu b) Strand.vectorMeasure ?_
  intro β U q v z
  refine Bins.Sum.issue (f:=fun y ↦ f (q y)) (v.number h.root) ?_
  intro δ D u l y hl hlt
  exact (tabGet (E:=Codec.vec) (deflt:=0)
    (f:=fun t (k : Fin (W.N (q (u t))).sqrt) ↦ f (q (u t)) k.val)
    (z.extend y) (fun t ↦ ⟨l t,hlt t⟩) hl).view

end Coarse
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
