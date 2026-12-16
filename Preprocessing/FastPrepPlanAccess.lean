import FastPrepHeadAddress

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

noncomputable def table (N : ℕ) := Direction.store N Direction.table

noncomputable def headers (N : ℕ) (C : ChartZ) :=
  (Level.header N (table N) C,Level.header N (table N) (transposeZ C))

theorem Job.data (h : Job W s' m' l' r') (r : Pages.Aux.Ready W)
    (hf : ∀ x, Strip.flat (frame W s' m' l' r' x) ≠ true)
    (c : Chart W.env (frame W s' m' l' r')) : Head.Data W (frame W s' m' l' r') :=
  ⟨h.input,c,h.start.val.sub c.origin.re,(h.start.max h.stop).val.sub c.origin.re,h.fits hf,r⟩

theorem Head.Data.headers (h : Head.Data W C') :
    Emits W (fun x ↦ (Codec.header.pair Codec.header).pack (headers (W.N x) (C' x)))
      (fun x ↦ precision (W.N x)) := by
  apply (Emits.join (e := Codec.header) (a' := fun x ↦ Level.header (W.N x)
    (table (W.N x)) (C' x)) h.header headerWidth.measured h.swap.header).rescale 3
  intro x _
  have := precisionPos (W.N x)
  omega

end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
