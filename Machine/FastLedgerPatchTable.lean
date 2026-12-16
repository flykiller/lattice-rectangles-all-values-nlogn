import FastLedgerPatchLoop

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
namespace Group
open Machine Machine.Mixed
variable {e' d' l r p' : ℕ}

namespace Patch
variable {xs ys : α → List ℤ} {idx size loc : α → ℕ} {value : α → ℤ}
variable {F : Codec γ} {A : α → ℕ → γ} {J : α → ℕ → ℕ} {B : α → ℕ → ℤ}

theorem Plan.issue (h : Plan W F size A) (hw : Writer W (fun x ↦ F.pack (A x 0)) t) :
    Issued W (fun x ↦ words (size x) (F.pack (A x (size x)))) (fun x ↦ fee (t x) (size x)) :=
  ⟨(h.write hw).emit,Spectrum.mergeBound (smallNatWord h.count (fun _ ↦ le_rfl))
    (h.range (fun _ ↦ le_rfl))⟩

def row (m : ℕ) (f : ℕ → ℕ) := Array.ofFn fun i : Fin m ↦ f i.val
def code := Codec.unsigned.array 0
def entry (m j : ℕ) := m+j+1

theorem measure : Measured code := Measured.array FixedWidth.unsigned.measured 0

theorem len (m : ℕ) (f : ℕ → ℕ) : (code.pack (row m f)).length = m+m+1 := by
  change (Codec.unsigned.arrayWords _).length = _
  rw [FixedWidth.unsigned.length,row,Array.size_ofFn,Nat.mul_one]

theorem cells (m : ℕ) (f : ℕ → ℕ) : code.pack (row m f) =
    (m:ℤ) :: ((List.range m).map (fun i : ℕ ↦ (i:ℤ)) ++ List.ofFn (fun j : Fin m ↦ (f j.val:ℤ))) := by
  change Codec.unsigned.arrayWords _ = _
  rw [Codec.arrayWords,Codec.offsets,Codec.contents,row,Array.size_ofFn,Array.toList_ofFn]
  congr 2
  · apply List.map_congr_left
    intro i hi
    rw [FixedWidth.unsigned.offset _ (by rw [Array.size_ofFn]; exact (List.mem_range.mp hi).le),Nat.mul_one]
  · change List.flatMap (fun x : ℕ ↦ [(x:ℤ)]) _ = _
    rw [← List.map_eq_flatMap,List.map_ofFn]
    rfl

theorem atIndex {f : ℕ → ℕ} (hj : j < m) (z : ℕ) :
    applied (code.pack (row m f)) (code.pack (row m (Function.update f j z))) (entry m j) (z:ℤ) := by
  refine ⟨by rw [len,entry];omega,?_⟩
  rw [cells,cells,entry,List.set_cons_succ,List.set_append_right _ _ (by simp)]
  simp only [List.length_map,List.length_range,Nat.add_sub_cancel_left]
  congr 2
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_set,List.getElem?_ofFn,List.getElem?_ofFn,List.length_ofFn]
  by_cases he : j=i
  · subst i
    simp [hj]
  · simp [he,Function.update_of_ne (Ne.symm he)]

end Patch
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
