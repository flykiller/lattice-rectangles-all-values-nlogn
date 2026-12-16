import FastPrepPathTips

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


namespace Charts
variable {ι : Type} {E : α → ι → ℤ}
variable {u' v' : α → VecZ} {a' D' : α → ℤ} {m' s' l' r' : α → ℕ}
variable {C' : α → ChartZ}
open Cells.Setup.Frame

open Line.Nodal
variable {path : α → Nodal.Path} {tip t' : α → Tips} {cond : α → Prop}

theorem flatValues (h : Tags (env W) tip) :
    Values W (fun x ↦ Codec.plan.pack (.flat (tip x))) := by
  let d := Codec.chart.pair (Codec.header.pair Codec.header)
  have hc := Values.const W (d.pack (Codec.noChart,Codec.noHeader,Codec.noHeader))
  exact (Values.single (Z.const 0)).join (h.values.join hc)

def frame (W : World α) (s' m' l' r' : α → ℕ) (x : α) :=
  Strip.chart (W.N x) (s' x) (m' x) (l' x) (r' x)

def plan (W : World α) (s' m' l' r' : α → ℕ) (T : α → Box.Store) (x : α) :=
  Level.prepare (W.N x) (T x) (s' x) (m' x) (l' x) (r' x)

theorem Input.flatPlan (h : Input W s' m') (hl : Num W.env l') (hr : Num W.env r')
    (T : α → Box.Store) (hf : ∀ x, Strip.flat (frame W s' m' l' r' x)) :
    Writer W (fun x ↦ Codec.plan.pack (plan W s' m' l' r' T x))
      (fun x ↦ precision (W.N x)) := by
  apply (flatValues (h.tips hl hr)).writer.eq
  intro x
  simp only [plan,Level.prepare,show Strip.flat (Strip.chart (W.N x) (s' x) (m' x)
      (l' x) (r' x)) = true from hf x,ite_true]

end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
