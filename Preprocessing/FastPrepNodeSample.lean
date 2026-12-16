import FastPrepNodeLoaded

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 188000
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Direct.sources
  LeafBank.material Direction.table Direction.store Direction.computed Catalogue.bank Level.prepare
  Direct.bits RadialNode.nodes RegData.vector

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Node
open Cells.Setup.Frame
variable {ι : Type} {E : α → ι → ℤ}
variable {d' e' i' j' s' m' l' r' a' b' c' : α → ℕ} {k' : ℕ}
variable {C' : α → ChartZ}

open Level Direct NodeEval
variable {v' : α → Direct.Payload} {z' : α → NearPacket} {t' : α → ℕ}
variable {u' : α → Leaf} {h' : α → Cache}
open Nodal (orders)

structure Data (W : World α) (t s m : α → ℕ) : Prop extends Cubes.Grid W where
  large : ∀ x, 2^32 ≤ W.N x
  origin : Num W.env t
  numerator : Num W.env s
  denominator : Num W.env m
  positive : ∀ x, 0 < m x

theorem Data.rat (h : Data W t' s' m') : Rational W.env W.N s' m' :=
  ⟨(Scale.sizes h.input h.root h.numerator).grid,h.denominator⟩

theorem Data.baseGrid (h : Data W t' s' m') : Grid W.env W.N t' :=
  (Scale.sizes h.input h.root h.origin).grid

theorem Data.extend (h : Data W t' s' m') (v : Extends U W q) :
    Data U (t' ∘ q) (s' ∘ q) (m' ∘ q) :=
  ⟨h.toGrid.extend v,fun y ↦ by rw [v.size]; exact h.large _,v.number h.origin,
    v.number h.numerator,v.number h.denominator,fun _ ↦ h.positive _⟩

theorem sample (h : Cubes.Grid W) (hl : ∀ x, 2^32 ≤ W.N x) (ht : Num W.env t')
    (hm : Num W.env m') (hp : ∀ x, 0 < m' x) (i : Transfer.I) :
    Data W t' (fun x ↦ (Direct.indexed (W.N x) (t' x) (m' x) i).1)
      (fun x ↦ (Direct.indexed (W.N x) (t' x) (m' x) i).2) := by
  have y := ((Num.const 16).mul h.root).mul hm
  have z := (ht.mul y).div (Scale.denominator h.input)
  refine ⟨h,hl,ht,((Num.const 1048576).mul z).add
    (Num.const (Catalogue.abscissae.getD i.val 0)),(Num.const 1048576).mul y,?_⟩
  intro x
  have := Nat.sqrt_pos.mpr (show 0 < W.N x by have := hl x; omega)
  have := hp x
  simp only [Direct.indexed]
  positivity

end Node
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
