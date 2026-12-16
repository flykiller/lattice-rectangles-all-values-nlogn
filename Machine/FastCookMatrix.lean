import FastCookSine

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

abbrev Cell := VecZ × VecZ
def cell (N H m k : ℕ) : Cell :=
  let A := WindowDigits.power N.sqrt (2^H) (WindowDigits.sine N H) m
  ((WindowDigits.get A 0 0 k,WindowDigits.get A 0 1 k),(WindowDigits.get A 1 0 k,WindowDigits.get A 1 1 k))

def lineAt (N H m : ℕ) := Array.ofFn fun k : Fin N.sqrt ↦ cell N H m k.val
def work (N H : ℕ) := Array.ofFn fun m : Fin N.sqrt ↦ lineAt N H m.val
def cells : Codec Cell := Codec.vec.pair Codec.vec
def lineCode := cells.array (0,0)
def matrix := lineCode.array #[]
def scaleAt (b : ℕ → ℕ) (N : ℕ) := outputBits N (b N)
def whole (b : ℕ → ℕ) := matrix.via (fun N ↦ work N (scaleAt b N))
def trig (b : ℕ → ℕ) := Codec.signed.via (fun N ↦ WindowDigits.sine N (scaleAt b N))
def result (b : ℕ → ℕ) := (Codec.signed.array 0).via (fun N ↦ WindowDigits.clipped N (b N))

theorem fixed : FixedWidth cells 5 := FixedWidth.vec.pair FixedWidth.vec
theorem lineSize (N H m : ℕ) : (lineAt N H m).size = N.sqrt := Array.size_ofFn
theorem workSize (N H : ℕ) : (work N H).size = N.sqrt := Array.size_ofFn

theorem readCell (hk : k < N.sqrt) (H m : ℕ) :
    (lineAt N H m).getD k (0,0) = cell N H m k := by
  simp [lineAt,Array.getD_eq_getD_getElem?,hk]

theorem readRow (hm : m < N.sqrt) (H : ℕ) :
    (work N H).getD m #[] = lineAt N H m := by
  simp [work,Array.getD_eq_getD_getElem?,hm]

theorem startCell (hk : k < N.sqrt) (H : ℕ) :
    cell N H 0 k = ((if k=0 then 2^H else 0,0),(0,if k=0 then 2^H else 0)) := by
  simp only [cell,WindowDigits.power,readTab hk]
  simp

def pairStep (D u : ℤ) (k : ℕ) (x prev : Cell) : Cell :=
  ((blend D u x.1.1 x.2.1,blend D u x.1.2 x.2.2),
    if k=0 then 0 else (blend D u prev.2.1 prev.1.1,blend D u prev.2.2 prev.1.2))

theorem nextCell (hk : k < N.sqrt) (H m : ℕ) :
    cell N H (m+1) k = pairStep (2^H) (WindowDigits.sine N H) k
      (cell N H m k) (cell N H m (k-1)) := by
  simp only [cell,WindowDigits.power,WindowDigits.next,readTab hk,pairStep]
  by_cases h : k = 0 <;> simp [h]

theorem trace (hk : k < N.sqrt) (H : ℕ) :
    (traceArray N H).getD k 0 =
      (cell N H (N.sqrt-1) k).1.1+(cell N H (N.sqrt-1) k).2.2 := by
  simp [traceArray,cell,Array.getD_eq_getD_getElem?,hk]

end Weights
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
