import FastLedgerAxesPlan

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
namespace Axes
open Line.ZTransform
variable {d' e' r l b H A u v z : ℕ} {dir : Bool}
open Strand
variable {S : α → Shape} {B : α → Task} {R : α → Layer} {b' : α → ℕ}

theorem feeEq (P : ℕ) (B : Task) :
    (∑ j ∈ range B.steps, fee P B j) = (B.shape.dims.map (rate B.span P)).sum := by
  let f := fun j : Fin B.steps ↦ fee P B j.val
  have he : List.ofFn f = B.route.map (rate B.span P) := by
    apply List.ext_getElem
    · rw [List.length_ofFn,List.length_map,Task.steps]
    · intro i hi hv
      have hh : i < B.route.length := by simpa using hv
      rw [List.getElem_ofFn,List.getElem_map]
      simp only [f,fee,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hh,Option.getD_some]
  rw [sum_range,← List.sum_ofFn,show List.ofFn (fun j : Fin B.steps ↦ fee P B j.val) =
    B.route.map (rate B.span P) from he,Task.route,List.map_reverse,List.sum_reverse]

theorem total (s : Shape) (L P : ℕ) :
    (s.dims.map (rate L P)).sum =
      214*setup s*P+430*L*height s+(1420*L+17)*s.dims.length := by
  induction s with
  | one => simp [Shape.dims,setup,height]
  | axis m => simp [Shape.dims,setup,height,rate,prep,add_assoc]
  | both a b ih ig =>
    rw [Shape.dims,List.map_append,List.sum_append,ih,ig,setup,height,List.length_append]
    ring

def initialTime (L : ℕ) := 4*(scratch L+1)+1+rowCost L+1
def budget (P : ℕ) (B : Task) :=
  214*setup B.shape*P+430*B.span*height B.shape+
    (2134*B.span+39)*B.steps + 1424*B.span+26

theorem fullTime (B : Task) (P : ℕ) (dir : Bool) :
    2*initialTime B.span+4+(∑ i ∈ range B.steps, fee P B i)+
      B.steps*(2*(memory.pack (layers B dir 0)).length+4) = budget P B := by
  rw [initialTime,rowCost,scratch,feeEq,total,space,budget,Task.steps,Task.route,List.length_reverse]
  ring

end Axes
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
