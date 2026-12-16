import FastPrepRankGroup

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

variable {s : Build.Shape} {u : VecZ} {flip : Bool}
attribute [local irreducible] Words.boxBits Words.boxSigned Catalogue.weights
  Direction.store Direction.table

theorem orderedLen (s : Build.Shape) (u : VecZ) (flip : Bool) :
    (Catalogue.arrange (2^s.1) (2^s.2) (u,flip)).length = (2^s.1+1)*(2^s.2+1) := by
  rw [Catalogue.arrange,List.length_mergeSort,Sorting.pointsLen]

structure BatchData (W : World α) (z : α → Build.Shape) (k' : α → Key) (u' : α → VecZ) :
    Prop where
  params : Params W z k'
  sorted : Aux.Ready W
  direction : V W.env u'
  dirOK : ∀ x, u' x ∈ directions (2^(z x).1) (2^(z x).2)
  keys : ∀ x, k' x ∈ keysZ (W.N x) globalCap
  large : ∀ x, 2^32 ≤ W.N x

namespace BatchData
attribute [local irreducible] Catalogue.marked Catalogue.arrange
set_option maxHeartbeats 128000

theorem extend (h : BatchData W z k' u') (v : Extends U W q) :
    BatchData U (fun y ↦ z (q y)) (fun y ↦ k' (q y)) (fun y ↦ u' (q y)) :=
  ⟨h.params.extend v,h.sorted.extend v,⟨v.scalar h.direction.re,v.scalar h.direction.im⟩,
    fun y ↦ h.dirOK (q y),fun y ↦ by rw [v.size]; exact h.keys _,fun y ↦ by
      rw [v.size]; exact h.large _⟩

theorem source (h : BatchData W z k' u') (flip : Bool) :
    Ranks.Source W (fun x ↦ Catalogue.arrange (2^(z x).1) (2^(z x).2) (u' x,flip))
      (fun x ↦ Catalogue.marked (W.N x) (z x) (k' x)) := by
  constructor
  · exact ((h.params.grid.a.add (Num.const 1)).mul
      (h.params.grid.b.add (Num.const 1))).eq (fun x ↦ (orderedLen _ _ _).symm)
  intro β U q i v hi ht
  have g := h.extend v
  have r := g.sorted.readPoints g.params.grid g.direction g.dirOK flip hi
    (fun y ↦ by simpa only [orderedLen] using ht y)
  refine ⟨r,?_⟩
  have hn : U.N = fun y ↦ W.N (q y) := funext v.size
  have hg := g.params.marked r
  rw [hn] at hg
  exact hg

end BatchData
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
