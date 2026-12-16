import FastPrepSortBound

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

theorem Params.extend (h : Params W.env tasks) (v : Frame.Extends U W q) :
    Params U.env (fun y ↦ tasks (q y)) :=
  ⟨v.number h.a,v.number h.b,v.scalar h.q.re,v.scalar h.q.im⟩

theorem smallRows (h : Params W.env tasks) (slope flip : Bool) :
    Frame.SmallItems W Codec.unsigned (fun x ↦ (tasks x).table slope flip) := by
  obtain ⟨D,t⟩ := (World.realize (h.count slope).val).narrow
  refine ⟨D,?_⟩
  intro x hx i hi z hz
  change z ∈ [(((tasks x).table slope flip)[i]:ℤ)] at hz
  rw [List.mem_singleton] at hz
  rw [hz,← Frame.getAt hi 0]
  have hl := hi.trans_eq (Job.tableSize ..)
  exact World.smallNatLe (t x hx) (Job.entryLt hl flip).le

theorem stream (h : Params W.env tasks) (slope flip : Bool) :
    Frame.Stream W Codec.unsigned 0 (fun x ↦ (tasks x).table slope flip)
      (charge tasks slope W) := by
  refine ⟨(h.count slope).eq (fun _ ↦ (Job.tableSize ..).symm),smallRows h slope flip,?_,?_⟩
  · apply (chosen h (h.count slope) slope flip).eq
    intro x
    exact congrArg Codec.unsigned.pack (Job.result (Job.positive (tasks x) slope) flip)
  · intro β U q i v _ hi hp
    have hu : Num U.env (fun y ↦ (tasks (q y)).entry slope flip (i y)) := hp
    refine ((chosen (h.extend v) hu slope flip).eq ?_).bound ?_
    · intro y
      exact congrArg Codec.unsigned.pack (Job.result ((hi y).trans_eq (Job.tableSize ..)) flip)
    · intro y _
      rw [charge,charge,v.size]

def time (J : Job) (slope : Bool) (N : ℕ) :=
  (precision N+J.len slope+4)*J.len slope+1

theorem writer (h : Params W.env tasks) (slope flip : Bool) :
    Frame.Writer W (fun x ↦ Codec.unsigned.arrayWords ((tasks x).table slope flip))
      (fun x ↦ time (tasks x) slope (W.N x)) := by
  apply ((stream h slope flip).writer Frame.FixedWidth.unsigned).bound
  intro x _
  rw [Job.tableSize]
  exact le_rfl

end Sorting
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
