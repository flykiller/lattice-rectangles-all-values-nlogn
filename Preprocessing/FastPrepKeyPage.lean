import FastPrepKeyPlane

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


namespace Pages
open Line.Build Cells.Setup.Frame
variable {δ : Type} {e : Codec γ} {y₀ : γ} {a' b' i' j' : α → ℕ}
variable {z : α → Build.Shape} {k' : α → Key} {u' : α → VecZ}
variable {b K L H M' : ℕ}

variable {s : Build.Shape} {u : VecZ} {flip : Bool}
attribute [local irreducible] Words.boxBits Words.boxSigned Catalogue.weights
  Direction.store Direction.table

variable {key : Key}
attribute [local irreducible] Catalogue.marked Catalogue.arrange Build.code
  Sums.record Sums.budget
namespace Atlas

noncomputable def page (N : ℕ) (s : Build.Shape) : Box.PageZ :=
  ⟨Direction.table (2^s.1) (2^s.2),writeKeys N globalCap (rowSet N s)⟩

noncomputable def pageTime (N : ℕ) := planeTime N (planeTime N (rowTime N))

theorem pageSize (h : admitted N s) : (Codec.page.pack (page N s)).length ≤ pageTime N := by
  apply planeSize (e := Codec.rows.plane #[]) #[]
  intro i _
  apply planeSize (e := Codec.rows) #[]
  intro j _
  exact rowSize h _

theorem emitPage (g : Grid W z) (r : Aux.Ready W) (hl : ∀ x, 2^32 ≤ W.N x) :
    Emits W (fun x ↦ Codec.page.pack (page (W.N x) (z x))) (fun x ↦ pageTime (W.N x)) := by
  apply plane (f' := fun x i ↦ writePlane (W.N x) globalCap
    (fun j ↦ rowSet (W.N x) (z x) (i,j))) (t := fun x ↦ planeTime (W.N x) (rowTime (W.N x)))
    g.input (Measured.rows.plane #[]) #[]
  intro β U q i v hi ht
  have hn := (g.extend v).input
  simp only [← v.size] -- normalize both radii to the same input
  apply plane (f' := fun y j ↦ rowSet (U.N y) (z (q y)) (i y,j))
    (t := fun y ↦ rowTime (U.N y)) hn Measured.rows #[]
  intro δ V' l j u hj hu
  have a := u.trans v
  have p : Params V' (fun y ↦ z (q (l y))) (fun y ↦ (i (l y),j y)) :=
    ⟨g.extend a,⟨u.scalar hi.re,u.scalar hi.im⟩,hj⟩
  have h := rows p (r.extend a)
    (fun y ↦ Finset.mem_product.mpr ⟨by rw [a.size]; exact ht _,by rw [u.size]; exact hu y⟩)
    (fun y ↦ by rw [a.size]; exact hl _)
  rw [show V'.N = fun y ↦ U.N (l y) from funext u.size] at h
  exact h

end Atlas
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
