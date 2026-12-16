import FastPrepSortState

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

theorem mag {R v : ℕ} {z : ℤ} (h : Width.Small R (v:ℤ)) (hz : z.natAbs ≤ v) :
    Width.Small R z := by
  have t := World.smallNatLe h hz
  change |z| ≤ _
  rw [← Int.natCast_natAbs]
  exact (le_abs_self _).trans t

theorem small (h : Params W.env tasks) (u : Num W.env prev) (slope flip : Bool) :
    ∃ D, ∀ x, 2^32 ≤ W.N x → ∀ i ≤ size tasks slope x, ∀ j,
      Width.Small (D*precision (W.N x)) (state tasks slope flip prev x i j) := by
  have hl := (((((h.count slope).add h.a).add h.b).add h.q.re.natAbs).add h.q.im.natAbs).add u
  obtain ⟨D,t⟩ := (World.realize hl.val).narrow
  refine ⟨D,?_⟩
  intro x hx i hi j
  have ht := t x hx
  have hu : (tasks x).sweep slope flip (prev x) i ≤ (tasks x).len slope := by
    rcases Job.legal (p := prev x) (flip := flip) (J := tasks x) (slope := slope) hi with g|g
    · exact g.le
    · exact g.1.le
  apply mag ht
  change i ≤ (tasks x).len slope at hi
  fin_cases j <;> simp [state,size] <;> omega

def charge (tasks : α → Job) (slope : Bool) (W : World α) (x : α) :=
  precision (W.N x)+(tasks x).len slope

theorem chosen (h : Params W.env tasks) (u : Num W.env prev) (slope flip : Bool) :
    Frame.Writer W (fun x ↦ Codec.unsigned.pack
      ((tasks x).sweep slope flip (prev x) ((tasks x).len slope))) (charge tasks slope W) :=
  Frame.timedWriter (timedIterate (S := state tasks slope flip prev) (d := size tasks slope) W
    (fun _ _ ↦ rfl) (small h u slope flip) (start h u slope flip) (update tasks slope flip prev) 6)
end Sorting
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
