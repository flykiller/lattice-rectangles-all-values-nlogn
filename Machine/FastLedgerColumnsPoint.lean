import FastLedgerColumnsValue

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
namespace Columns
open Strand
variable {I J D E R : α → ℕ} {a' b' d' e' r l : ℕ} {ord wt : Bool}
variable {u : ∀ x, Poles.U (D x)}

def pair (N d : ℕ) (ord : Bool) (u : Poles.U d) :=
  (saved N d ord false u,saved N d ord true u)
def pairCode := Bins.Sum.code.pair Bins.Sum.code

def point (N d : ℕ) (ord : Bool) (u : Poles.U d) :=
  (pair N d ord u,value N d ord u)
def pointCode := pairCode.pair Codec.vec
def cost (N d : ℕ) := 12*FactorsList.count d+precision N+36

theorem measurePair : Measured pairCode := Measured.pair Bins.Sum.measure _
theorem measurePoint : Measured pointCode := Measured.pair FixedWidth.vec.measured _

theorem words (N d : ℕ) (ord : Bool) (u : Poles.U d) :
    (pointCode.pack (point N d ord u)).length = 26 := by
  rw [pointCode,point,Codec.pairLength,pairCode,pair,Codec.pairLength,saved,saved,
    Bins.Sum.length,Bins.Sum.length,FixedWidth.vec]

theorem Data.issue (h : Data W D ord) (hu : Num W.env (fun x ↦ val (u x))) :
    Issued W (fun x ↦ pointCode.pack (point (W.N x) (D x) ord (u x)))
      (fun x ↦ cost (W.N x) (D x)) := by
  have ha := Issued.pair Bins.Sum.measure (h.build (u:=u) false hu) (h.build (u:=u) true hu)
  have he := Issued.next (F:=pairCode) (f:=fun x ↦ pair (W.N x) (D x) ord (u x))
    (ys:=fun x ↦ Codec.vec.pack (Columns.value (W.N x) (D x) ord (u x))) (r:=fun x ↦ precision (W.N x))
    ha measurePair (by
      intro β U q v g
      have hh := h.extend v
      let z := fun y ↦ u (q y)
      have hr : Packed U pairCode (fun y ↦ pair (U.N y) (D (q y)) ord (z y)) :=
        g.eq (fun y ↦ by rw [v.size])
      have ht := hh.value (u:=z) (v.number hu) (hh.digit (u:=z) false hr.split.1)
        (hh.digit (u:=z) true hr.split.2)
      have hf := Issued.vec ht
      rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at hf
      exact hf)
  exact he.bound (by intro x _;rw [cost,Bins.Sum.time];omega)

end Columns
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
