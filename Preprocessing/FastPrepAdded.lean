import FastPrepPrefix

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

def linked (V : Image) (k : ℕ) (e : Codec γ) (A : Array γ) (i : ℕ) : Image :=
  Function.update (V.arrayState k e A i) (k+1+i) (e.offset A i:ℤ)

def added (V : Image) (k : ℕ) (e : Codec γ) (A : Array γ) (i : Fin A.size) :=
  (V.linked k e A i).fill (k+1+A.size+e.offset A i) (e.pack A[i.val])

theorem linkedEq (V : Image) (k : ℕ) (e : Codec γ) (hi : i < A.size) :
    V.linked k e A i = Function.update
      ((V.fill (k+1) (links e A (i+1))).fill (k+1+A.size) (prefixWords e A i)) k (i:ℤ) := by
  rw [linked,arrayState,Function.update_comm (by omega : k ≠ k+1+i),
    patch _ _ _ (by omega : k+1+i < k+1+A.size),
    linksNext,append,linksLength,single]

theorem addedEq (V : Image) (k : ℕ) (e : Codec γ) (i : Fin A.size) :
    V.added k e A i = Function.update
      ((V.fill (k+1) (links e A (i.val+1))).fill (k+1+A.size)
        (prefixWords e A (i.val+1))) k (i.val:ℤ) := by
  rw [added,linkedEq _ _ _ i.isLt,wordsNext e i.isLt,append,← patch _ _ _ (by omega)]
  rfl

theorem arrayStep (V : Image) (k : ℕ) (e : Codec γ) (i : Fin A.size) :
    Function.update (V.added k e A i) k (↑(i.val+1):ℤ) =
      V.arrayState k e A (i.val+1) := by
  rw [addedEq,Function.update_idem]
  rfl

theorem arrayIndex (V : Image) (k : ℕ) (e : Codec γ) (A : Array γ) (i : ℕ) :
    V.arrayState k e A i k = (i:ℤ) := Function.update_self _ _ _

theorem addedIndex (V : Image) (k : ℕ) (e : Codec γ) (i : Fin A.size) :
    V.added k e A i k = (i.val:ℤ) := by rw [addedEq,Function.update_self]

end Image
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
