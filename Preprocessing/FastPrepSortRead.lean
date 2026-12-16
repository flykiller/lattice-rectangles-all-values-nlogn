import FastPrepSortWriter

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

theorem Job.pointsEntry (J : Job) (flip : Bool) (hi : i < J.len false) :
    (Catalogue.arrange J.a J.b (J.u,flip))[i]? =
      some (J.atIndex false (J.entry false flip i)) :=
  Job.lookup hi flip

theorem Job.directionEntry (J : Job) (hi : i < J.len true) :
    (Direction.table J.a J.b)[i]? = some (J.atIndex true (J.entry true false i)) := by
  rw [Direction.table,List.getElem?_toArray]
  exact Job.lookup hi false

theorem readAt (h : Params W.env tasks)
    (ht : Codec.unsigned.ArrayView W (fun x ↦ (tasks x).table slope flip)) (hi : Num W.env idx) :
    V W.env (fun x ↦ (tasks x).atIndex slope ((tasks x).entry slope flip (idx x))) :=
  h.atNum slope (ht.getD hi 0)

theorem readPoint (h : Params W.env tasks)
    (ht : Codec.unsigned.ArrayView W (fun x ↦ (tasks x).table false flip)) (hi : Num W.env idx)
    (hg : ∀ x, idx x < (tasks x).len false) :
    V W.env (fun x ↦ (Catalogue.arrange (tasks x).a (tasks x).b
      ((tasks x).u,flip)).toArray.getD (idx x) 0) := by
  apply (readAt h ht hi).eq
  intro x
  rw [Array.getD_eq_getD_getElem?,List.getElem?_toArray,Job.pointsEntry _ _ (hg x),Option.getD_some]

theorem readDirection (h : Params W.env tasks)
    (ht : Codec.unsigned.ArrayView W (fun x ↦ (tasks x).table true false)) (hi : Num W.env idx)
    (hg : ∀ x, idx x < (tasks x).len true) :
    V W.env (fun x ↦ (Direction.table (tasks x).a (tasks x).b).getD (idx x) 0) := by
  apply (readAt h ht hi).eq
  intro x
  rw [Array.getD_eq_getD_getElem?,Job.directionEntry _ (hg x),Option.getD_some]

end Sorting
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
