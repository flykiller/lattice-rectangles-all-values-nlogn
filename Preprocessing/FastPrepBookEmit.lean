import FastPrepBookJob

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
  Direction.store Direction.table

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Lift
open Cells.Setup.Frame Transfer
variable {d D u₀ b l z : ℕ} {u' d' e' i' j' s' m' l' r' : α → ℕ}

theorem emit (g : Sizes W d' e' u') (r : Pages.Aux.Ready W) (h : Side) :
    Emits W (fun x ↦ Codec.indexes.pack (book h (W.N x) (d' x) (e' x) (u' x)))
      (fun x ↦ Charts.indexTime (W.N x) (d' x)) := by
  unfold book Charts.indexTime arrTime
  apply Emits.tabulate (Measured.array Charts.planWidth.measured (.flat .empty)) (g.root.div g.down)
  intro β U q i v hi ht
  apply Emits.tabulate Charts.planWidth.measured (v.number (Charts.slots g.toGrid g.down))
  intro δ V' l j u hj _
  have s := u.trans v
  have t := (g.extend s).job h (u.number hi) hj (fun y ↦ by rw [s.size]; exact ht _)
  have a := t.entry (r.extend s)
  unfold Charts.plan at a
  rw [show V'.N = fun y ↦ W.N (q (l y)) from funext s.size] at a
  exact a

theorem bookLength (h : Side) (N d D u : ℕ) :
    (Codec.indexes.pack (book h N d D u)).length = Charts.indexLen N d := by
  unfold book
  apply Charts.fixedTab (e := Codec.plan.array (.flat .empty))
  intro i
  exact Charts.fixedTab (e := Codec.plan) (fun _ ↦ Charts.planWidth _)

theorem indexCost (hn : 2^32 ≤ N) (hs : localSlots N d ≤ 393216*N) :
    Charts.indexTime N d ≤ (4*393216+5)*(N*precision N) ∧
      Charts.indexLen N d ≤ (51*393216+3)*N := by
  rw [Charts.sizeEq,Charts.timeEq]
  have hp := precisionPos N
  have h := Nat.mul_le_mul (show precision N+3 ≤ 4*precision N by omega) hs
  rw [show 4*precision N*(393216*N) = 4*393216*(N*precision N) by ring] at h
  have := Nat.le_mul_of_pos_right N hp
  have := Charts.rowCount N d
  constructor <;> omega

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
