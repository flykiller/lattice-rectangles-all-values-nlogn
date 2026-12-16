import FastPrepHeadSlope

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

namespace Head
open Line.Build Pages
variable {z : Build.Shape} {u : VecZ} {flip : Bool} {code : OrderCode} {z' : α → Build.Shape}
variable {u' : α → VecZ} {code' : α → OrderCode}
attribute [local irreducible] Words.boxBits Catalogue.weights Direction.table Direction.store

variable {i'' : α → ℕ}

structure Data (W : World α) (C' : α → ChartZ) : Prop where
  input : Num W.env W.N
  chart : Chart W.env C'
  lo : Z W.env (fun x ↦ (C' x).s.l)
  hi : Z W.env (fun x ↦ (C' x).s.r)
  fits : ∀ x, Fits (W.N x) (C' x)
  aux : Pages.Aux.Ready W

namespace Data
theorem extend (h : Data W C') (v : Extends U W q) : Data U (fun x ↦ C' (q x)) :=
  ⟨(v.number h.input).eq (fun _ ↦ (v.size _).symm),
    ⟨v.number h.chart.A,v.number h.chart.B,v.scalar h.chart.a,v.scalar h.chart.b,
      ⟨v.scalar h.chart.origin.re,v.scalar h.chart.origin.im⟩,v.scalar h.chart.j,v.scalar h.chart.k⟩,
    v.scalar h.lo,v.scalar h.hi,fun x ↦ by rw [v.size]; exact h.fits _,h.aux.extend v⟩

theorem swap (h : Data W C') : Data W (fun x ↦ transposeZ (C' x)) :=
  ⟨h.input,transpose h.chart,h.lo,h.hi,fun x ↦ (h.fits x).swap,h.aux⟩

theorem grid (h : Data W C') : Pages.Grid W (fun x ↦ shape (C' x)) :=
  Charts.grid h.input h.chart h.fits

theorem sizeNum (h : Data W C') : Num W.env (fun x ↦ (directionsFor (C' x)).size) :=
  ((h.grid.b.add (Num.const 1)).mul (((Num.const 2).mul h.grid.a).add (Num.const 3))).eq
    (fun x ↦ (size (C' x)).symm)

theorem read (h : Data W C') (hi : Num W.env i'')
    (ht : ∀ x, i'' x < (directionsFor (C' x)).size) :
    V W.env (fun x ↦ (directionsFor (C' x)).getD (i'' x) 0) :=
  h.aux.readDirs h.grid hi (fun x ↦ by simpa only [size] using ht x)

theorem slopeSearch (h : Data W C') :
    Search.Input W (fun x ↦ directionsFor (C' x))
      (fun x ↦ Box.leSlope (C' x).s.a (C' x).s.b) := by
  refine ⟨h.sizeNum,fun x ↦ by rw [size]; positivity,?_⟩
  intro β U q i v hi ht
  exact slope (v.scalar h.chart.a) (v.scalar h.chart.b) ((h.extend v).read hi ht)

end Data
end Head
end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
