import FastPrepSumBlock
import FastStoreBlock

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

attribute [local irreducible] Catalogue.marked Catalogue.arrange
namespace Sums

variable {key : Key}

theorem bounded (h : BatchData W z k' u') (flip : Bool) :
    Limited W (fun x ↦ Codec.block.pack (record (W.N x) (z x) (k' x) (u' x) flip)) := by
  obtain ⟨D,d⟩ := BSize.blockWidth
  refine ⟨D,?_⟩
  intro x hx
  have hc : (u' x,flip) ∈ orderCodes (2^(z x).1) (2^(z x).2) :=
    Finset.mem_product.mpr ⟨h.dirOK x,Finset.mem_univ _⟩
  exact (BSize.block hx (h.params.grid.good x) (h.keys x) hc).up (d _ hx)

theorem limited (h : BatchData W z k' u') (flip : Bool) :
    Limited W (fun x ↦ payload (W.N x) (z x) (k' x) (u' x) flip) := by
  have u := bounded h flip
  simp only [packed] at u
  exact u.split.2.split.2

theorem single (h : BatchData W z k' u') (flip : Bool) (j : Fin (numFields Build.Q Build.D)) :
    Limited W (fun x ↦ Codec.vecList.pack (row (termFor (W.N x) (z x) (k' x) j)
      (source (z x) (u' x) flip))) :=
  Limited.ofFn (e := Codec.vecList) (g := fun x j ↦
    row (termFor (W.N x) (z x) (k' x) j) (source (z x) (u' x) flip)) (limited h flip) j

end Sums
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
