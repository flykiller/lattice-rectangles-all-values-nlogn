import FastStoreDimensions

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N i j k : ℕ} 

namespace Cells.World
open Line Line.Fixed RegularCount Tensor
variable {α β γ : Type} {d : Codec α} {e : Codec β} {v : α} {u : β}
variable {L R B C : ℕ}

namespace BSize
open Codec Cells.Calc
open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits
  regDigitsAt fieldDigitsAt
open Level Transfer
attribute [local irreducible] Transfer.line RadialNode.nodes LeafPath.computedTree
variable {A : ℕ → Weights} {H D m r b t : ℕ} {w p : Bool} {V : BankZ} {G : ChildZ} {q : ReadZ}

def bankCost (N L : ℕ) :=
  Enclosed.cost (N.sqrt+1) (Enclosed.cost (16*N.sqrt*tagLimit N) (pileCost (tagLimit N) L))

theorem bankWidth {f : ℕ → ℕ} (h : Linear f) :
    LogWidth (fun N ↦ bankCost N (f N)) :=
  cost (LogWidth.root.add (LogWidth.fixed 1))
    (cost (((LogWidth.fixed 16).mul LogWidth.root).mul tagWidth) (pileSize h))

theorem bank (hs : ShapeOK N V) (ht : TagBank (tagLimit N) V)
    (hz : Level.Bounded H V) (hf : layerFits L V) :
    Enclosed (bankCost N L) (Codec.bank.pack V) :=
  planeBound (d := Codec.pile) [] hs (fun i _ j _ ↦ pile (ht i j) (hz i j) (hf i j))

def tripleCost (B : ℕ) := B+(B+B+1)+1

theorem triple {f : ℕ → ℕ} (h : LogWidth f) : LogWidth (fun N ↦ tripleCost (f N)) :=
  (h.add ((h.add h).add (LogWidth.fixed 1))).add (LogWidth.fixed 1)

theorem layerSize (A : ℕ → Weights) (b k N : ℕ) (w p : Bool) (R : ReadZ)
    (hf : layersFit L (Level.build A b k N w p R)) :
    Enclosed (tripleCost (bankCost N L)) (Codec.layers.pack (Level.build A b k N w p R)) := by
  obtain ⟨hl,hm,hh⟩ := Level.depth A b k N w p R
  obtain ⟨a,b',c⟩ := tagsBuild A b k N w p R
  obtain ⟨x,y,z⟩ := shapes A b k N w p R
  exact (bank x a hh hf.1).joined ((bank y b' hm hf.2.1).joined (bank z c hl hf.2.2))

theorem layers (w p : Bool) :
    Family Codec.layers (fun N ↦ (queryTree w p N).layers) := by
  obtain ⟨K,h⟩ := preparedLayers
  refine ⟨_,triple (bankWidth (Linear.bit.mul K)),fun N hn ↦ ?_⟩
  have ht := h N hn w p
  simp only [queryTree,LeafPath.computedTree,Level.make] at ht ⊢
  exact layerSize _ _ _ _ _ _ _ ht

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
