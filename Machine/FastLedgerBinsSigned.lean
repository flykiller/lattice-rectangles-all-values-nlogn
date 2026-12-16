import FastLedgerTermsTally
import FastLedgerPatchTable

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
namespace Bins
open Strand Ledger.Group
variable {d' e' r l : ℕ} {u v : ℕ → ℤ}
variable {addr : α → ℕ → ℕ} {f : α → ℕ → ℤ}

def row (m : ℕ) (f : ℕ → ℤ) := Array.ofFn fun i : Fin m ↦ f i.val
def code := Codec.signed.array 0
def entry (m j : ℕ) := m+j+1

theorem measure : Measured code := Measured.array FixedWidth.signed.measured 0

theorem len (m : ℕ) (f : ℕ → ℤ) : (code.pack (row m f)).length = m+m+1 := by
  change (Codec.signed.arrayWords _).length = _
  rw [FixedWidth.signed.length,row,Array.size_ofFn,Nat.mul_one]

theorem cells (m : ℕ) (f : ℕ → ℤ) : code.pack (row m f) =
    (m:ℤ) :: ((List.range m).map (fun i : ℕ ↦ (i:ℤ)) ++ List.ofFn (fun j : Fin m ↦ f j.val)) := by
  change Codec.signed.arrayWords _ = _
  rw [Codec.arrayWords,Codec.offsets,Codec.contents,row,Array.size_ofFn,Array.toList_ofFn]
  congr 2
  · apply List.map_congr_left
    intro i hi
    rw [FixedWidth.signed.offset _ (by rw [Array.size_ofFn]; exact (List.mem_range.mp hi).le),Nat.mul_one]
  · change List.flatMap (fun x : ℤ ↦ [x]) _ = _
    rw [← List.map_eq_flatMap,List.map_ofFn]
    rfl

theorem atIndex {f : ℕ → ℤ} (hj : j < m) (z : ℤ) :
    Patch.applied (code.pack (row m f)) (code.pack (row m (Function.update f j z))) (entry m j) z := by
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

def value (a : ℕ → ℕ) (g : ℕ → ℤ) (i j : ℕ) : ℤ :=
  ∑ r ∈ range i, if a r = j then g r else 0

def state (m : ℕ) (a : ℕ → ℕ) (g : ℕ → ℤ) (i : ℕ) := row m (value a g i)

theorem advance (a : ℕ → ℕ) (g : ℕ → ℤ) (i : ℕ) :
    value a g (i+1) = Function.update (value a g i) (a i) (value a g i (a i)+g i) := by
  funext j
  simp only [value,sum_range_succ]
  by_cases h : j = a i
  · subst j; simp
  · simp [Ne.symm h,Function.update_of_ne h,value]

theorem replace {a : ℕ → ℕ} (g : ℕ → ℤ) (hi : a i < m) :
    Patch.applied (code.pack (state m a g i)) (code.pack (state m a g (i+1)))
      (entry m (a i)) (value a g i (a i)+g i) := by
  rw [state,state,advance]
  exact atIndex hi _

end Bins
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
