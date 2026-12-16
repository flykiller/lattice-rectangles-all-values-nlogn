import FastPrepHeadDirection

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

theorem orderedLen (C : ChartZ) :
    (ordered C).size = (2^(shape C).1+1)*(2^(shape C).2+1) := by
  rw [ordered,List.size_toArray]
  exact Pages.orderedLen _ (select C).1 (select C).2

structure Chosen (W : World α) (C' : α → ChartZ) : Prop extends Data W C' where
  direction : V W.env (fun x ↦ (select (C' x)).1)
  flip : Flag W.env (fun x ↦ (select (C' x)).2)

namespace Chosen
theorem extend (h : Chosen W C') (v : Extends U W q) : Chosen U (fun x ↦ C' (q x)) :=
  ⟨h.toData.extend v,⟨v.scalar h.direction.re,v.scalar h.direction.im⟩,v.scalar h.flip⟩

theorem read (h : Chosen W C') (hi : Num W.env i')
    (ht : ∀ x, i' x < (ordered (C' x)).size) :
    V W.env (fun x ↦ (ordered (C' x)).getD (i' x) 0) := by
  have hh (x : α) := (Finset.mem_product.mp (mem (h.fits x))).1
  have g (b : Bool) := h.aux.readPoints h.grid h.direction hh b hi
    (fun x ↦ by simpa only [orderedLen] using ht x)
  apply (V.select h.flip (g true) (g false)).eq
  intro x
  simp only [ordered]
  obtain ⟨u,b,he⟩ : ∃ u b, select (C' x) = (u,b) := ⟨_,_,rfl⟩
  cases b <;> simp [he]

theorem search (h : Chosen W C') (hf : Z W.env f) :
    Search.Input W (fun x ↦ ordered (C' x))
      (fun x u ↦ decide ((C' x).s.a*u.1+(C' x).s.b*u.2 ≤ f x)) := by
  refine ⟨((h.grid.a.add (Num.const 1)).mul (h.grid.b.add (Num.const 1))).eq
    (fun x ↦ (orderedLen (C' x)).symm),fun x ↦ by rw [orderedLen]; positivity,?_⟩
  intro β U q i v hi ht
  have t := (h.extend v).read hi ht
  exact Sorting.flagLe (((v.scalar h.chart.a).mul t.re).add ((v.scalar h.chart.b).mul t.im))
    (v.scalar hf)

end Chosen
end Head
end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
