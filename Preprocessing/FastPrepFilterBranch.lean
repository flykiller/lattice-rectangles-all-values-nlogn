import FastPrepFilterAddress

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


namespace Pages
open Line.Build Cells.Setup.Frame
variable {δ : Type} {e : Codec γ} {y₀ : γ} {a' b' i' j' : α → ℕ}
variable {z : α → Build.Shape} {k' : α → Key} {u' : α → VecZ}
variable {b K L H M' : ℕ}

namespace Ranks
variable {xs : List VecZ} {pick : VecZ → Bool}
variable {src : α → List VecZ} {keep : α → VecZ → Bool}

variable {map' : β → α} {idx : β → ℕ}

namespace Pass
variable (h : Pass X n src keep)
include h

theorem link (hi : ∀ y, idx y < steps src (map' y))
    (ok : ∀ y, keep (map' y) (point (src (map' y)) (idx y))) :
    (loopFrame X n src keep map' idx).Builds (nextFrame X n src keep map' idx).data
      (fun _ ↦ 1) := by
  have v := h.initial map' idx
  have r := (h.input.extend v).value (h.number (fun y ↦ (hi y).le)) (fun y ↦ (hi y).le)
  apply write _ (((v.number h.plan.start).add (Num.const 1)).add r) (r.mul (Num.const 2)).val
  intro y hy
  have hl := (selected (hi y) (ok y)).1
  refine ⟨(h.plan.low _ ⟨hy.large,hy.room⟩).trans ?_,lt_of_lt_of_le ?_
    (h.room (map' y) ⟨hy.large,hy.room⟩)⟩ <;> dsimp only <;> omega

theorem emit (hi : ∀ y, idx y < steps src (map' y))
    (ok : ∀ y, keep (map' y) (point (src (map' y)) (idx y))) :
    (nextFrame X n src keep map' idx).Builds (doneFrame X n src keep map' idx).data
      (fun _ ↦ 1) := by
  have v := writing X n src keep map' idx
  have a := (h.input.data v (h.hitNumber hi) hi).1
  exact (Fields.vector a).save (h.located hi ok)

theorem take (hi : ∀ y, idx y < steps src (map' y))
    (ok : ∀ y, keep (map' y) (point (src (map' y)) (idx y))) :
    (loopFrame X n src keep map' idx).Builds
      (fun y ↦ state X n src keep (map' y) (idx y+1)) (fun _ ↦ 1) := by
  have start := (h.link hi ok).next (h.emit hi ok)
  have he : (doneFrame X n src keep map' idx).Address (fun y ↦ n (map' y)) :=
    fun _ hy ↦ h.plan.address _ ⟨hy.large,hy.room⟩
  have ht := write he ((h.final map' idx).number h.plan.start)
    ((h.lastNumber hi).add (Num.const 1)).val
  apply (start.next ht).eq
  intro y _ i _ _
  exact congrFun (push _ _ (hi y) (ok y)) i

theorem leave (hi : ∀ y, idx y < steps src (map' y))
    (no : ∀ y, ¬keep (map' y) (point (src (map' y)) (idx y))) :
    (loopFrame X n src keep map' idx).Builds
      (fun y ↦ state X n src keep (map' y) (idx y+1)) (fun _ ↦ 1) := by
  have he : (loopFrame X n src keep map' idx).Address (fun y ↦ n (map' y)) :=
    fun _ hy ↦ h.plan.address _ ⟨hy.large,hy.room⟩
  have ht := write he ((h.initial map' idx).number h.plan.start)
    ((h.number (fun y ↦ (hi y).le)).add (Num.const 1)).val
  apply ht.eq
  intro y _ i _ _
  exact congrFun (skip _ _ (hi y) (no y)) i

end Pass
end Ranks
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
