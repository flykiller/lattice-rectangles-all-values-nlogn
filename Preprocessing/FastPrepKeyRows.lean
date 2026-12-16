import FastPrepSumBudget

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

noncomputable def rowSet (N : ℕ) (s : Build.Shape) (key : Key) :=
  orders (2^s.1) (2^s.2) (Sums.record N s key)

noncomputable def rowTime (N : ℕ) := orderBudget N (Sums.budget N)

theorem rowSize (h : admitted N s) (key : Key) :
    (Codec.rows.pack (rowSet N s key)).length ≤ rowTime N :=
  (orderLength (e := Codec.block) (f := Sums.record N s key) Box.empty
    (fun u _ flip ↦ Sums.space h key u flip)).trans ((orderBoth ..).trans (orderTimeLe h))

theorem rows (h : Params W z k') (r : Aux.Ready W) (hk : ∀ x, k' x ∈ keysZ (W.N x) globalCap)
    (hl : ∀ x, 2^32 ≤ W.N x) :
    Emits W (fun x ↦ Codec.rows.pack (rowSet (W.N x) (z x) (k' x)))
      (fun x ↦ rowTime (W.N x)) := by
  apply Emits.bound (t := fun x ↦ orderTime (2^(z x).1) (2^(z x).2) (Sums.budget (W.N x)))
    _ (fun x _ ↦ orderTimeLe (h.grid.allowed x))
  apply writeOrders (f' := fun x ↦ Sums.record (W.N x) (z x) (k' x))
    Measured.block Box.empty h.grid.a h.grid.b
  intro β U q u v hu ht flip
  have g : BatchData U (fun y ↦ z (q y)) (fun y ↦ k' (q y)) u :=
    ⟨h.extend v,r.extend v,hu,ht,fun y ↦ by rw [v.size]; exact hk _,fun y ↦ by
      rw [v.size]; exact hl _⟩
  have hh := Sums.writeBlock g flip
  have hn : U.N = fun y ↦ W.N (q y) := funext v.size
  rw [hn] at hh
  exact hh

end Atlas
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
