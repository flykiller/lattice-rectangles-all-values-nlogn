import FastPrepPlanCost
import FastStoreIndex

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 195000
attribute [local irreducible] Level.prepare Level.slots Level.width Transfer.localSize Transfer.rep
  Direction.store Direction.table Level.index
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

theorem fullWriter (g : Cubes.Grid W) (r : Pages.Aux.Ready W) (w p : Bool) :
    Emits W (fun x ↦ Codec.indices.pack (queryTree w p (W.N x)).plans)
      (fun x ↦ W.N x*precision (W.N x)) :=
  (plans g r w p).rescale (4*393216+17) (fun _ hx ↦ time hx)

theorem program (h : X.HasRoot) (hp : ∀ x, X.Sound x → divisionSpace (X.N x) ≤ n x)
    (r : Pages.Aux.Ready (X.before n)) (l : X.Located n (fun x ↦ length (X.N x)))
    (w p : Bool) :
    X.Supplies n Codec.indices (fun x ↦ (queryTree w p (X.N x)).plans)
      (fun x ↦ X.N x*precision (X.N x)) ∧
    ∀ x, X.Sound x → (Codec.indices.pack (queryTree w p (X.N x)).plans).length ≤
      (51*393216+11)*X.N x := by
  have g : Cubes.Grid (X.before n) := ⟨X.beforeInput n,h.atDirectory hp⟩
  refine ⟨(fullWriter g r w p).supply (f' := fun N ↦ (queryTree w p N).plans)
    ⟨l.low,?_,l.start⟩ (BSize.indices w p),?_⟩
  · intro x hx
    rw [sameLength]
    exact l.high x hx
  · intro x hx
    rw [sameLength]
    exact space hx.large

end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
