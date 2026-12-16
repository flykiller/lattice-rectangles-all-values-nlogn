import FastPrepSearchNum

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


namespace Search
open Cells.Setup.Frame
variable {ι : Type} {E : α → ι → ℤ}
variable {t' : α → Array VecZ} {check : α → VecZ → Bool}
variable {d' a' b' i' j' : α → ℕ}
variable {test : VecZ → Bool} {D : Array VecZ} {a b d l : ℕ}

structure Input (W : World α) (t' : α → Array VecZ) (check : α → VecZ → Bool) : Prop where
  size : Num W.env (fun x ↦ (t' x).size)
  pos : ∀ x, 0 < (t' x).size
  test : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
    Num U.env i → (∀ y, i y < (t' (q y)).size) →
    Flag U.env (fun y ↦ check (q y) ((t' (q y)).getD (i y) 0))

namespace Input

theorem depthNum (h : Input W t' check) : Num W.env (fun x ↦ depth (t' x)) :=
  Scale.ceilLog (h.size.add (Num.const 1))

theorem start (h : Input W t' check) :
    Num W.env (fun x ↦ word (check x) (t' x) 0) :=
  encoded (S := fun x ↦ (0,(t' x).size)) h.size h.depthNum ⟨Num.const 0,h.size⟩

theorem guard {i : β → ℕ} (h : Input W t' check) (v : Extends U W q)
    (hw : Num U.env (fun y ↦ word (check (q y)) (t' (q y)) (i y))) :
    Z U.env (fun y ↦ if i y < depth (t' (q y)) then 1 else 0) := by
  have t := (fields (v.number h.size) hw).2
  apply ((Z.const 0).lt t.val).eq
  intro y
  simp only [Nat.cast_pos,Nat.sub_pos_iff_lt]

theorem next {i : β → ℕ} (h : Input W t' check) (v : Extends U W q)
    (hw : Num U.env (fun y ↦ word (check (q y)) (t' (q y)) (i y))) :
    Num U.env (fun y ↦ word (check (q y)) (t' (q y)) (i y+1)) := by
  have hs := v.number h.size
  obtain ⟨a,c⟩ := fields hs hw
  have hp := h.test v a.probe (fun y ↦ probeLt _ (valid ..) (h.pos _))
  apply (encoded hs (c.sub (Num.const 1)) (a.update hp)).eq
  intro y
  rw [word,Nat.sub_sub]
  conv => rhs; rw [walk,Function.iterate_succ_apply']
  rfl

end Input
end Search
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
