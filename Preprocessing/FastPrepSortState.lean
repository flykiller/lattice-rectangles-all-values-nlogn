import FastPrepTimedWriter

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

theorem Params.choice (h : Params E tasks) (slope flip : Bool)
    (u : Num E prev) (i : Num E idx) (j : Num E best) :
    Flag E (fun x ↦ (tasks x).choose slope flip (prev x) (idx x) (best x)) := by
  have t := h.count slope
  exact flagAnd (flagOr (natEq u t) (flagNeg (h.before slope flip i u)))
    (flagOr (natEq j t) (h.before slope flip i j))

def size (tasks : α → Job) (slope : Bool) (x : α) := (tasks x).len slope
def state (tasks : α → Job) (slope flip : Bool) (prev : α → ℕ) (x : α) (j : ℕ) : Fin 7 → ℤ :=
  ![↑(size tasks slope x-j),(tasks x).a,(tasks x).b,(tasks x).u.1,(tasks x).u.2,prev x,
    (tasks x).sweep slope flip (prev x) j]

theorem start (h : Params W.env tasks) (u : Num W.env prev) (slope flip : Bool) (j : Fin 7) :
    Z (env W) (fun x ↦ state tasks slope flip prev x 0 j) := by
  fin_cases j
  · exact (number (h.count slope)).val
  · exact (number h.a).val
  · exact (number h.b).val
  · exact scalar h.q.re
  · exact scalar h.q.im
  · exact (number u).val
  · exact (number (h.count slope)).val

theorem update (tasks : α → Job) (slope flip : Bool) (prev : α → ℕ) (j : Fin 7) :
    Z (line (size tasks slope) (state tasks slope flip prev))
      (fun y ↦ state tasks slope flip prev y.1 (y.2.val+1) j) := by
  let d := size tasks slope
  let E := line d (state tasks slope flip prev)
  have read := fun j ↦ Z.input (E := E) j
  have count : Num E (fun y ↦ d y.1-y.2.val) := read 0
  have h : Params E (fun y ↦ tasks y.1) := ⟨read 1,read 2,read 3,read 4⟩
  have u : Num E (fun y ↦ prev y.1) := read 5
  have b : Num E (fun y ↦ (tasks y.1).sweep slope flip (prev y.1) y.2.val) := read 6
  have i : Num E (fun y ↦ y.2.val) := ((h.count slope).sub count).eq (fun y ↦
    Nat.sub_sub_self y.2.isLt.le)
  fin_cases j
  · exact ((count.sub (Num.const 1)).eq (m := fun y ↦ d y.1-(y.2.val+1))
      (by intro; rw [Nat.sub_sub])).val
  · exact read 1
  · exact read 2
  · exact read 3
  · exact read 4
  · exact read 5
  · exact (Num.select (h.choice slope flip u i b) i b).val

end Sorting
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
