import FastPrepPlanAccess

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

def tailCodec := Codec.chart.pair (Codec.header.pair Codec.header)

noncomputable def record (N : ℕ) (C : ChartZ) := (C,headers N C)

theorem Job.record (h : Job W s' m' l' r') (r : Pages.Aux.Ready W)
    (hf : ∀ x, Strip.flat (frame W s' m' l' r' x) ≠ true) :
    Emits W (fun x ↦ tailCodec.pack (record (W.N x) (frame W s' m' l' r' x)))
      (fun x ↦ precision (W.N x)) := by
  apply Emits.rescale (t := fun x ↦ precision (W.N x)+precision (W.N x)+1) _ 3
    (by intro x _; have := precisionPos (W.N x); omega)
  apply Emits.joinThen (e := Codec.chart) (a' := frame W s' m' l' r')
    (ys := fun x ↦ (Codec.header.pair Codec.header).pack
      (headers (W.N x) (frame W s' m' l' r' x)))
    (r := fun x ↦ precision (W.N x)) (fields (h.chart h.start r')).writer.emit chartWidth.measured
  intro β U q v c
  have hn := funext v.size
  have g := h.extend v
  have hf' : ∀ y, Strip.flat (frame U (fun x ↦ s' (q x)) (fun x ↦ m' (q x))
      (fun x ↦ l' (q x)) (fun x ↦ r' (q x)) y) ≠ true := by
    intro y
    rw [frame,hn]
    exact hf _
  have hh := g.data (r.extend v) hf' (by unfold frame; rw [hn]; exact c)
  have ht := hh.headers
  unfold frame at ht
  rw [hn] at ht
  exact ht

theorem Job.boxPlan (h : Job W s' m' l' r') (r : Pages.Aux.Ready W)
    (hf : ∀ x, Strip.flat (frame W s' m' l' r' x) ≠ true) :
    Emits W (fun x ↦ Codec.plan.pack (plan W s' m' l' r' (fun y ↦ table (W.N y)) x))
      (fun x ↦ precision (W.N x)) := by
  have a := (Fields.single (Z.const (E := W.env) 1)).writer
  have b := (Values.const W (Codec.tips.pack .empty)).writer
  have t := Emits.joinRight a (Emits.joinRight b (h.record r hf))
  apply (t.eq ?_).rescale 5
  · intro x _
    have := precisionPos (W.N x)
    omega
  · intro x
    have hh := hf x
    unfold frame at hh
    rw [plan,Level.prepare,ite_eq_right hh]
    rfl

end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
