import FastPrepNodeLeaf
import FastRadialNodes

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
  LeafBank.material Direction.table Direction.computed Catalogue.bank Level.prepare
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

theorem sourcesEq (N : ℕ) :
    (Direct.sources N).boxes = Charts.table N ∧ (Direct.sources N).count = orders ∧
    (Direct.sources N).degree = Build.Q := by
  have eq : 6*(Nodal.stepsFor matrixBits+1) = Build.Q := by unfold Build.Q; rfl
  have o : Nodal.stepsFor matrixBits+1 = orders := by unfold Nodal.orders; rfl
  simp only [Direct.sources,Catalogue.bitsEq,Direction.computedEq,o,eq,Catalogue.widthEq]
  exact ⟨rfl,trivial,trivial⟩

theorem atFocus (N s d t k l r : ℕ) (w : Bool) :
    Direct.loadAt (Direct.sources N) N t w s d (.focused k l r) =
      .focused k (nearAt N s d orders Build.Q (Charts.table N)
        (Level.prepare N (Charts.table N) t k l r)) := by
  obtain ⟨a,b,c⟩ := sourcesEq N
  simp only [Direct.loadAt,a,b,c,nearAt]

theorem atLeaf (N s d t l r : ℕ) (w : Bool) :
    Direct.loadAt (Direct.sources N) N t w s d (.whole l r) =
      .whole l (r-l) (Short.fetchZ N (LeafBank.material N w) s d l) := by
  cases w <;> unfold Direct.sources <;> rfl

theorem boxesEq (N : ℕ) (w p : Bool) : (queryTree w p N).boxes = Charts.table N := by
  simp only [queryTree,LeafPath.computedTree,Level.make,Charts.table]

end Node
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
