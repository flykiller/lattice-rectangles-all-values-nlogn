import FastPrepSortTie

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
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Sorting
open Line.Build
variable {slope flip : Bool}

variable {ι : Type} {E : α → ι → ℤ} {tasks : α → Job} {J : Job} {x₀ y₀ : α → VecZ}
variable {c₁ c₂ : α → Bool} {idx best prev : α → ℕ}

namespace Job

def tagged (J : Job) (slope flip : Bool) :=
  (J.src slope).zipIdx.mergeSort (List.zipIdxLE (J.cmp slope flip))

def table (J : Job) (slope flip : Bool) := ((J.tagged slope flip).map Prod.snd).toArray
def entry (J : Job) (slope flip : Bool) (i : ℕ) := (J.table slope flip).getD i 0

theorem taggedLen (J : Job) (slope flip : Bool) :
    (J.tagged slope flip).length = J.len slope := by
  simp only [tagged,List.length_mergeSort,List.length_zipIdx,lenEq]

theorem tableSize (J : Job) (slope flip : Bool) :
    (J.table slope flip).size = J.len slope := by
  simp only [table,List.size_toArray,List.length_map,taggedLen]

theorem unique (J : Job) (slope flip : Bool) : (J.tagged slope flip).Nodup := by
  apply (List.mergeSort_perm _ _).nodup_iff.mpr
  rw [List.nodup_iff_eq_of_getElem_eq]
  intro i j _ _ h
  simp only [List.getElem_zipIdx,Nat.zero_add,Prod.mk.injEq] at h
  exact h.2

theorem member {v : VecZ × ℕ} (h : v ∈ J.tagged slope flip) :
    v.2 < J.len slope ∧ v.1 = J.atIndex slope v.2 := by
  have ht := List.mem_zipIdx_iff_getElem?.mp (List.mem_mergeSort.mp h)
  have hi := (List.getElem?_eq_some_iff.mp ht).choose
  rw [lenEq] at hi
  exact ⟨hi,Option.some.inj (ht.symm.trans (atEq hi))⟩

theorem entryEq (hi : i < (J.tagged slope flip).length) :
    J.entry slope flip i = (J.tagged slope flip)[i].2 := by
  have hj : i < (J.table slope flip).size := by rw [tableSize,← taggedLen J slope flip]; exact hi
  rw [entry,Frame.getAt hj]
  simp only [table,List.getElem_toArray,List.getElem_map]

theorem hasTag (hi : i < (J.tagged slope flip).length) :
    (J.tagged slope flip)[i] =
      (J.atIndex slope (J.entry slope flip i),J.entry slope flip i) := by
  rw [entryEq hi]
  exact Prod.ext (member (List.getElem_mem hi)).2 rfl

theorem entryLt (hi : i < J.len slope) (flip : Bool) : J.entry slope flip i < J.len slope := by
  have hh : i < (J.tagged slope flip).length := by rw [taggedLen]; exact hi
  rw [entryEq hh]
  exact (member (List.getElem_mem hh)).1

theorem entryOnto (hi : i < J.len slope) (flip : Bool) :
    ∃ j < J.len slope, J.entry slope flip j = i := by
  have ht : (J.atIndex slope i,i) ∈ J.tagged slope flip :=
    List.mem_mergeSort.mpr (List.mem_zipIdx_iff_getElem?.mpr (atEq hi))
  obtain ⟨j,hj,h⟩ := List.getElem_of_mem ht
  exact ⟨j,hj.trans_eq (taggedLen ..),(entryEq hj).trans (congrArg Prod.snd h)⟩

theorem lookup (hi : i < J.len slope) (flip : Bool) :
    ((J.src slope).mergeSort (J.cmp slope flip))[i]? =
      some (J.atIndex slope (J.entry slope flip i)) := by
  have hj : i < (J.tagged slope flip).length := by rw [taggedLen]; exact hi
  rw [← List.mergeSort_zipIdx,List.getElem?_map]
  change ((J.tagged slope flip)[i]?).map _ = _
  rw [List.getElem?_eq_getElem hj,hasTag hj]
  rfl

end Job
end Sorting
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
