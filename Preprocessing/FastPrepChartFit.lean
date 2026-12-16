import FastPrepChartEntry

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

variable {C : ChartZ} {D d l b : ℕ} {d' e' i' j' : α → ℕ}
open Transfer

theorem Job.extend (h : Job W s' m' l' r') (v : Extends U W q) :
    Job U (fun x ↦ s' (q x)) (fun x ↦ m' (q x)) (fun x ↦ l' (q x)) (fun x ↦ r' (q x)) := by
  have g : Cubes.Grid U := (show Cubes.Grid W from ⟨h.input,h.grid.root⟩).extend v
  exact ⟨⟨(Scale.sizes g.input g.root (v.number h.grid.sample)).grid,v.number h.length,
    fun x ↦ h.pos _,fun x ↦ by rw [v.size]; exact h.large _⟩,g.input,v.number h.start,
    v.number h.stop,fun x ↦ by rw [v.size]; exact h.bound _⟩

theorem Job.fits (h : Job W s' m' l' r')
    (hf : ∀ x, Strip.flat (frame W s' m' l' r' x) ≠ true) (x : α) :
    Fits (W.N x) (frame W s' m' l' r' x) :=
  Charts.fits (h.pos x) (h.bound x) (hf x)

theorem grid (hn : Num W.env W.N) (c : Chart W.env C')
    (h : ∀ x, Fits (W.N x) (C' x)) : Pages.Grid W (fun x ↦ shape (C' x)) :=
  ⟨hn,Scale.ceilLog c.A,Scale.ceilLog c.B,c.A.eq (fun x ↦ (h x).first),
    c.B.eq (fun x ↦ (h x).second),fun x ↦ (h x).good⟩

theorem transpose (c : Chart E C') : Chart E (fun x ↦ transposeZ (C' x)) :=
  ⟨c.B,c.A,c.b,c.a,c.origin,c.k,c.j⟩

theorem both (h : Job W s' m' l' r') (c : Chart W.env (frame W s' m' l' r'))
    (hf : ∀ x, Strip.flat (frame W s' m' l' r' x) ≠ true) :
    Pages.Grid W (fun x ↦ shape (frame W s' m' l' r' x)) ∧
    Pages.Grid W (fun x ↦ shape (transposeZ (frame W s' m' l' r' x))) :=
  ⟨grid h.input c (h.fits hf),grid h.input (transpose c) (fun x ↦ (h.fits hf x).swap)⟩

end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
