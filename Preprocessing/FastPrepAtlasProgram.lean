import FastPrepAtlasLinear
import FastStorePages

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
  Sums.factor Sums.record page book

variable (w' p' : Bool)
noncomputable def words (N : ℕ) := Codec.boxes.pack (queryTree w' p' N).boxes

theorem space (hn : 2^32 ≤ N) : (words w' p' N).length ≤ scale*N := by
  unfold words
  rw [← boxes]
  exact (size N).trans (totalBound hn)

theorem fullWriter (r : Aux.Ready W) (hn : Num W.env W.N) :
    Emits W (fun x ↦ words w' p' (W.N x)) (fun x ↦ scale*W.N x) :=
  (same r hn w' p').bound (fun _ hx ↦ totalBound hx)

theorem program (r : Aux.Ready (X.before n))
    (l : X.Located n (fun x ↦ (words w' p' (X.N x)).length)) :
    X.Supplies n Codec.boxes (fun x ↦ (queryTree w' p' (X.N x)).boxes)
      (fun x ↦ scale*X.N x) :=
  Emits.supply (f' := fun N ↦ (queryTree w' p' N).boxes)
    (fullWriter w' p' r (X.beforeInput n)) l (BSize.boxes w' p')

theorem withOrders (hn : Num W.env W.N) {ys : α → List ℤ}
    (step : ∀ {β : Type} {U : World β} {q : β → α}, Extends U W q → Aux.Ready U →
      Emits U (fun y ↦ ys (q y)) (fun y ↦ t (q y))) :
    Emits W (fun x ↦ World.join (Aux.tape (W.N x)) (ys x))
      (fun x ↦ Aux.bound*W.N x+t x+1) := by
  apply Emits.joinPacked (e := Aux.layout) (a' := fun x ↦ Aux.all (W.N x))
    (Aux.fullWriter hn) Aux.layoutSize
  intro β U q v h
  exact step v (h.eq (fun y ↦ congrArg Aux.all (v.size y).symm))

end Atlas
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
