import FastPrepKeep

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

def links (e : Codec γ) (A : Array γ) (i : ℕ) :=
  (List.range i).map (fun q ↦ (e.offset A q:ℤ))

def prefixWords (e : Codec γ) (A : Array γ) (i : ℕ) :=
  (A.toList.take i).flatMap e.pack

theorem linksLength (e : Codec γ) (A : Array γ) (i : ℕ) :
    (links e A i).length = i := by simp [links]

theorem linksNext (e : Codec γ) (A : Array γ) (i : ℕ) :
    links e A (i+1) = links e A i ++ [(e.offset A i:ℤ)] := by
  simp only [links,List.range_succ,List.map_append,List.map_cons,List.map_nil]

theorem wordsNext (e : Codec γ) (hi : i < A.size) :
    prefixWords e A (i+1) = prefixWords e A i ++ e.pack A[i] := by
  have ht : i < A.toList.length := by simpa only [Array.length_toList]
  simp only [prefixWords,List.take_succ_eq_append_getElem ht,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,Array.getElem_toList]

theorem offsetNext (e : Codec γ) (hi : i < A.size) :
    e.offset A (i+1) = e.offset A i + (e.pack A[i]).length := by
  change (prefixWords e A (i+1)).length = _
  rw [wordsNext e hi,List.length_append]
  rfl

theorem offsetEnd (e : Codec γ) (A : Array γ) :
    e.offset A A.size = (e.contents A).length := by
  simp only [Codec.offset,Codec.contents,List.take_of_length_le
    (by simp : A.toList.length ≤ A.size)]

def arrayState (V : Image) (k : ℕ) (e : Codec γ) (A : Array γ) (i : ℕ) : Image :=
  Function.update (((V.fill (k+1) (links e A i)).fill (k+1+A.size) (prefixWords e A i))) k (i:ℤ)

theorem arrayZero (V : Image) (k : ℕ) (e : Codec γ) (A : Array γ) :
    V.arrayState k e A 0 = Function.update V k 0 := rfl

theorem arrayEnd (V : Image) (k : ℕ) (e : Codec γ) (A : Array γ) :
    V.arrayState k e A A.size = V.fill k (e.arrayWords A) := by
  rw [arrayState,patch _ _ _ (by omega),patch _ _ _ (by omega),Codec.arrayWords,fill,
    append,Codec.offsetsLength]
  simp only [links,Codec.offsets,prefixWords,Codec.contents,List.take_of_length_le
    (by simp : A.toList.length ≤ A.size)]

end Image
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
