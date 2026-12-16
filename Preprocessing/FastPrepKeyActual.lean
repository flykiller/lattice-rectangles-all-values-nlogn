import FastPrepKeyStore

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

namespace Atlas
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  Catalogue.makeLine Transfer.line LeafBank.material RadialNode.nodes
  RegData.sample CyclicRow.build Interp.prepare Regular.build Fields.build Radial.build
  Level.build Sums.budget

theorem actual (N : ℕ) : book N = Direction.store N Direction.table := by
  simp only [book,store,slot,admitted,limit,blank,page,
    Direction.store,Catalogue.bank,Catalogue.bankFrom,Catalogue.rows,Short.radius]
  rfl

theorem boxes (N : ℕ) (w p : Bool) : book N = (queryTree w p N).boxes := by
  rw [actual]
  simp only [queryTree,LeafPath.computedTree,Level.make]

theorem same (r : Aux.Ready W) (hn : Num W.env W.N) (w p : Bool) :
    Emits W (fun x ↦ Codec.boxes.pack (queryTree w p (W.N x)).boxes)
      (fun x ↦ total (W.N x)) := by
  apply (emit r hn).eq
  intro x
  rw [boxes _ w p]

end Atlas
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
