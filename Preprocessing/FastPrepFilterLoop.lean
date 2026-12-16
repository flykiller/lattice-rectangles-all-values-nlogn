import FastPrepFilterBranch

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

theorem step :
    (X.stage (steps src) (state X n src keep)).Builds
      (nextImage (steps src) (state X n src keep)) (fun _ ↦ 2) := by
  let d := steps src
  let q := fun y : Step d ↦ y.1
  let i := fun y : Step d ↦ y.2.val
  let b := fun y : Step d ↦ keep (q y) (point (src (q y)) (i y)) = true
  have v := h.initial q i
  have hi : ∀ y, i y < steps src (q y) := fun y ↦ y.2.isLt
  have ht := (h.input.data v (h.number (fun y ↦ (hi y).le)) hi).2
  apply Frame.branch (b := b) (t := fun _ ↦ 1) ht
  · exact h.take (β := Subtype b) (map' := fun y ↦ q y.val) (idx := fun y ↦ i y.val)
      (fun y ↦ hi y.val) (fun y ↦ y.property)
  · exact h.leave (β := Subtype (fun y ↦ ¬b y)) (map' := fun y ↦ q y.val) (idx := fun y ↦ i y.val)
      (fun y ↦ hi y.val) (fun y ↦ y.property)

theorem run :
    X.Builds (fun x ↦ state X n src keep x (steps src x)) (fun x ↦ 3*steps src x+1) := by
  let Y := X.change (X.putAt n (fun _ ↦ 0))
  have start := write h.plan.address (h.plan.full.number h.plan.start) (Z.const 0)
  have hc : Y.Builds (fun x ↦ state X n src keep x (steps src x))
      (fun x ↦ 3*steps src x+1) := by
    apply loopFixed (X := Y) (d := steps src) (S := state X n src keep) (t := fun _ ↦ 2) _ h.ready h.step
    intro x
    simp only [state,cursor,zero,Image.arrayZero,Function.update_idem]
    rfl
  exact start.compose hc (fun _ _ ↦ Nat.succ_pos _) (fun _ _ ↦ le_rfl)

theorem writeAll :
    X.Saves n (fun x ↦ Codec.vec.arrayWords (out src keep x))
      (fun x ↦ 3*(src x).length+1) := by
  let Y := X.change (fun x ↦ state X n src keep x (steps src x))
  have ext : Extends Y.world (X.before n) id := h.initial id (steps src)
  have addr : Y.Address n := fun _ hy ↦ h.plan.address _ ⟨hy.large,hy.room⟩
  have finish' := write addr (ext.number h.plan.start) (ext.number h.input.total).val
  apply (h.run.compose finish' (fun _ _ ↦ le_rfl) (fun _ _ ↦ Nat.succ_pos _)).eq
  intro x _ i _ _
  simp only [putAt,Y,change,state,cursor,steps,Function.update_idem,finish,filled,out,id_eq]
  rw [← Image.arrayEnd,Image.arrayState,Function.update_idem]

end Pass
end Ranks
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
