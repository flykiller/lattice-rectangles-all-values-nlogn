import FastBrushBuffers
import FastLedgerTempRun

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
namespace Roll
open Chunk Canopy
open Line.ZTransform (load)
variable {b : ℕ} {ord : Bool} {I B J : α → ℕ}

noncomputable def column (N b : ℕ) (ord : Bool) :=
  Array.ofFn fun j : Fin (MainFFT.len N) ↦ stage N ord b j.val
noncomputable def both (N b : ℕ) := (column N b false,column N b true)
def pairCode := Codec.vecList.pair Codec.vecList
def code := Ledger.Group.Patch.code.pair pairCode
noncomputable def page (N b : ℕ) := (Temp.blank (Portion.capacity N+1),both N b)
def count (N : ℕ) := 6*MainFFT.len N + 3
def length (N : ℕ) := 2*Portion.capacity N+4+count N

theorem measurePair : Measured pairCode := Measured.pair vectorMeasure _
theorem measure : Measured code := Measured.pair measurePair _

theorem words (N b : ℕ) : (pairCode.pack (both N b)).length = count N := by
  simp only [both,pairCode,Codec.pairLength,Strand.vectorWords,column,Array.size_ofFn,count]
  omega

theorem pageSize (N b : ℕ) : (code.pack (page N b)).length = length N := by
  change (Temp.saved (Portion.capacity N) (pairCode.pack (both N b))).length = _
  rw [Temp.savedLength,words,length]

theorem columnSize (N b : ℕ) (ord : Bool) : (column N b ord).size = MainFFT.len N := Array.size_ofFn

theorem value (N b : ℕ) (ord : Bool) (hj : j < MainFFT.len N) :
    load (column N b ord) j = stage N ord b j := by
  simp only [load,column,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hj,
    Option.getD_some]

theorem available (h : Cook.Inputs W) : Num W.env (fun x ↦ Portion.capacity (W.N x)) :=
  (Num.const 425).mul h.input

theorem cells (h : Cook.Inputs W) : Num W.env (fun x ↦ count (W.N x)) :=
  ((Num.const 6).mul (Numbers.len h)).add (Num.const 3)

theorem measured (h : Cook.Inputs W) : Num W.env (fun x ↦ length (W.N x)) :=
  (((Num.const 2).mul (available h)).add (Num.const 4)).add (cells h)

theorem read (u : Packed W code (fun x ↦ page (W.N x) (B x))) (hj : Num W.env J)
    (hl : ∀ x, J x < MainFFT.len (W.N x)) (ord : Bool) :
    V W.env (fun x ↦ stage (W.N x) ord (B x) (J x)) := by
  have hh : Packed W Codec.vecList (fun x ↦ column (W.N x) (B x) ord) := by
    cases ord
    · exact u.split.2.split.1
    · exact u.split.2.split.2
  exact (tabGet (E:=Codec.vec) (deflt:=0)
    (f:=fun x (j : Fin (MainFFT.len (W.N x))) ↦ stage (W.N x) ord (B x) j.val) hh
    (fun x ↦ ⟨J x,hl x⟩) hj).view

end Roll
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
