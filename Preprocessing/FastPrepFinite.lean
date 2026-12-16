import FastPrepPhase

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
namespace Frame
variable {W : World α} {U : World β} {q : β → α} {xs ys : α → List ℤ}


variable {e : Codec γ} {v' : α → Fin k → γ}

theorem FixedWidth.fixed (h : FixedWidth e j) (k : ℕ) :
    FixedWidth (e.fixed k) (k+k*j+1) := by
  intro u
  change (e.arrayWords (Array.ofFn u)).length = _
  rw [h.length,Array.size_ofFn]

theorem FixedWidth.offsets (h : FixedWidth e j) (v : Fin k → γ) :
    e.offsets (Array.ofFn v) = (List.range k).map (fun i ↦ (↑(i*j):ℤ)) := by
  rw [Codec.offsets,Array.size_ofFn]
  apply List.map_congr_left
  intro i hi
  have hh : i ≤ (Array.ofFn v).size := by
    rw [Array.size_ofFn]
    exact (List.mem_range.mp hi).le
  rw [h.offset _ hh]

namespace Values

theorem const (W : World α) (ls : List ℤ) : Values W (fun _ ↦ ls) := by
  induction ls with
  | nil => exact .nil
  | cons z _ ih => exact .cons (Z.const z) ih

theorem ofFn (h : ∀ i, Values W (fun x ↦ e.pack (v' x i))) :
    Values W (fun x ↦ (List.ofFn (v' x)).flatMap e.pack) := by
  induction k with
  | zero =>
    simp only [List.ofFn_zero,List.flatMap_nil]
    exact .nil
  | succ k ih =>
    simp only [List.ofFn_succ,List.flatMap_cons]
    exact (h 0).append (ih (v' := fun x j ↦ v' x j.succ) (fun j ↦ h j.succ))

theorem fixed (he : FixedWidth e j)
    (h : ∀ i, Values W (fun x ↦ e.pack (v' x i))) :
    Values W (fun x ↦ (e.fixed k).pack (v' x)) := by
  simp only [Codec.fixed,Codec.arrayWords,he.offsets,Array.size_ofFn,Codec.contents,
    Array.toList_ofFn]
  exact .cons (Z.nat k) ((const W _).append (ofFn h))

theorem column {v : α → Words.Vector}
    (h : ∀ i, V (SeriesWork.env W) (fun x ↦ v x i)) :
    Values W (fun x ↦ Codec.column.pack (v x)) :=
  fixed (v' := v) FixedWidth.vec (fun i ↦ vector (h i))

end Values
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
