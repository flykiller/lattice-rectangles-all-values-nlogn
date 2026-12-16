import FastPrepDense

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}
open World
namespace Image
variable {e : Codec γ} {A : Array γ} {V : Image}

theorem oldOffset (V : Image) (k : ℕ) (e : Codec γ) (hj : j < i) (hi : i ≤ A.size) :
    V.arrayState k e A i (k+1+j) = (e.offset A j:ℤ) := by
  have ht : j < (List.range i).length := by simpa only [List.length_range]
  have he : (links e A i)[j]? = some (e.offset A j:ℤ) := by
    rw [links,List.getElem?_map,List.getElem?_eq_getElem ht,List.getElem_range]
    rfl
  rw [arrayState,Function.update_of_ne (by omega : k+1+j ≠ k),outside _ _ _ (by omega)]
  exact inside he _ _

theorem oldData (V : Image) (k : ℕ) (e : Codec γ) (hj : j < A.size) {z : ℤ}
    (hz : (e.pack A[j])[i]? = some z) :
    V.arrayState k e A (j+1) (k+1+A.size+e.offset A j+i) = z := by
  have he : (prefixWords e A (j+1))[e.offset A j+i]? = some z := by
    rw [wordsNext e hj,List.getElem?_append_right
      (show (prefixWords e A j).length ≤ e.offset A j+i from Nat.le_add_right _ _)]
    change (e.pack A[j])[e.offset A j+i-e.offset A j]? = _
    rw [Nat.add_sub_cancel_left,hz]
  rw [arrayState,Function.update_of_ne (by omega : k+1+A.size+e.offset A j+i ≠ k),
    Nat.add_assoc (k+1+A.size) (e.offset A j)]
  exact inside he _ _

theorem oldSize {B : Array (Array γ)} (V : Image) (k : ℕ) (e : Codec γ)
    (deflt : γ) (hj : j < B.size) :
    V.arrayState k (e.array deflt) B (j+1)
      (k+1+B.size+(e.array deflt).offset B j) = (B[j].size:ℤ) :=
  oldData (i := 0) V k _ hj rfl
end Image
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
