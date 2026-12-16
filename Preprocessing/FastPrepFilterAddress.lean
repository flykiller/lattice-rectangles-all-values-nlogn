import FastPrepFilterSetup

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

theorem number (hi : ∀ y, idx y ≤ steps src (map' y)) :
    Num (loopFrame X n src keep map' idx).world.env idx := by
  have v := h.initial map' idx
  exact readAt (v.number h.plan.start) (v.number h.input.length) hi
    (fun _ hy ↦ h.plan.address _ ⟨hy.large,hy.room⟩) (fun _ _ ↦ cursorAt ..)

theorem ready : X.CanTest (steps src) (state X n src keep) := by
  have v := h.initial (fun y : Step (fun x ↦ steps src x+1) ↦ y.1) (fun y ↦ y.2.val)
  exact Codec.testLt (h.number (fun y ↦ Nat.le_of_lt_succ y.2.isLt)) (v.number h.input.length)

theorem hitNumber (hi : ∀ y, idx y < steps src (map' y)) :
    Num ((nextFrame X n src keep map' idx).before (loc n src keep map' idx)).env idx := by
  have v := writing X n src keep map' idx
  apply beforeIndex (v.number h.plan.start) (v.number h.input.length) (fun y ↦ (hi y).le)
  · intro y hy
    exact ⟨h.plan.low _ ⟨hy.large,hy.room⟩,by unfold loc place; omega⟩
  · exact fun _ _ ↦ linkedAt ..

theorem lastNumber (hi : ∀ y, idx y < steps src (map' y)) :
    Num (doneFrame X n src keep map' idx).world.env idx := by
  have v := h.final map' idx
  exact readAt (v.number h.plan.start) (v.number h.input.length) (fun y ↦ (hi y).le)
    (fun _ hy ↦ h.plan.address _ ⟨hy.large,hy.room⟩) (fun _ _ ↦ addedAt ..)

theorem room (x : α) (hx : X.Sound x) :
    n x+1+(kept (keep x) (src x)).size+(kept (keep x) (src x)).size*2 ≤ X.space x := by
  have ht := h.plan.high x hx
  rw [FixedWidth.vec.length,out] at ht
  omega

theorem located (hi : ∀ y, idx y < steps src (map' y))
    (ok : ∀ y, keep (map' y) (point (src (map' y)) (idx y))) :
    (nextFrame X n src keep map' idx).Located (loc n src keep map' idx) (fun _ ↦ 2) := by
  have v := writing X n src keep map' idx
  have a := (h.input.extend v).value (h.hitNumber hi) (fun y ↦ (hi y).le)
  have b := v.number h.input.total
  refine ⟨?_,?_,(((v.number h.plan.start).add (Num.const 1)).add b).add (a.mul (Num.const 2))⟩
  · intro y hy
    apply (h.plan.low _ ⟨hy.large,hy.room⟩).trans
    unfold loc place
    omega
  · intro y hy
    have hl := (selected (hi y) (ok y)).1
    apply le_trans _ (h.room (map' y) ⟨hy.large,hy.room⟩)
    unfold loc place
    omega

end Pass
end Ranks
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
