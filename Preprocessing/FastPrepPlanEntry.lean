import FastPrepPlanBox

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 128000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Charts
variable {ι : Type} {E : α → ι → ℤ}
variable {u' v' : α → VecZ} {a' D' : α → ℤ} {m' s' l' r' : α → ℕ}
variable {C' : α → ChartZ}
open Cells.Setup.Frame

variable {C : ChartZ} {D d l b : ℕ} {d' e' i' j' : α → ℕ}
open Transfer

theorem Job.entry (h : Job W s' m' l' r') (r : Pages.Aux.Ready W) :
    Emits W (fun x ↦ Codec.plan.pack (plan W s' m' l' r' (fun y ↦ table (W.N y)) x))
      (fun x ↦ precision (W.N x)) := by
  apply Emits.rescale (t := fun x ↦ precision (W.N x)+(precision (W.N x)+1)) _ 3
    (by intro x _; have := precisionPos (W.N x); omega)
  apply Emits.slowCases (b := fun x ↦ Strip.flat (frame W s' m' l' r' x))
    (flat (h.chart h.start r')) (fun x ↦ by rw [planWidth _]; decide)
  · intro β U q v hf
    have g := h.extend v
    have hn := funext v.size
    have a := g.flatPlan g.start g.stop (fun y ↦ table (U.N y)) (by
      intro y
      unfold frame
      rw [hn]
      exact hf _)
    unfold plan at a ⊢
    rw [hn] at a
    exact a.emit
  · intro β U q v hf
    have hn := funext v.size
    have a := (h.extend v).boxPlan (r.extend v) (by
      intro y
      unfold frame
      rw [hn]
      exact hf _)
    unfold plan at a ⊢
    rw [hn] at a
    exact a

end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
