import FastPrepOrderTable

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

variable {s : Build.Shape} {u : VecZ} {flip slope : Bool}
open Sorting

set_option maxHeartbeats 128000
namespace Aux

theorem rowWriter (h : Grid W z) : Emits W (fun x ↦ rows.pack (data (z x)).2)
    (fun x ↦ orderBudget (W.N x) (budget (W.N x))) := by
  apply Emits.bound (t := fun x ↦ orderTime (2^(z x).1) (2^(z x).2) (budget (W.N x)))
  · apply writeOrders (t := fun x ↦ budget (W.N x))
      (f' := fun x u p ↦ (job (z x) u).table false p) seqSize #[] h.a h.b
    intro β U q c v hc _ p
    exact (seqWriter (h.extend v) hc false p).bound (fun y _ ↦ by rw [v.size])
  · exact fun _ _ ↦ orderTimeLe (h.allowed _)

theorem pageWriter : Produce page (fun _ ↦ data) charge := by
  intro α W z h
  exact Emits.join (a' := fun x ↦ (job (z x) 0).table true false)
    (seqWriter h (V.const 0) true false) seqSize (rowWriter h)

theorem empty (W : World α) : Fields W (fun _ ↦ page.pack blank) :=
  .cons (Z.const 1) (.cons (Z.const 0) (.cons (Z.const 0) .nil))

theorem writer (h : Num W.env W.N) :
    Emits W (fun x ↦ layout.pack (all (W.N x))) (fun x ↦ total (W.N x)) :=
  writeStore (f' := fun _ ↦ data) (c' := charge) (e := page) (y₀ := blank)
    pageWriter empty (fun _ ↦ Nat.succ_pos _) pageSize h

end Aux
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
