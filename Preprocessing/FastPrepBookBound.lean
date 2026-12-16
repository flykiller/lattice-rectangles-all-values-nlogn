import FastPrepBookEmit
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
attribute [local irreducible] Level.prepare Level.width Transfer.localSize Transfer.rep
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

open BSize

theorem pageSize (hn : 2^32 ≤ N) (h : Side) (hu : 0 < u₀ ∧ u₀ ≤ d) (D : ℕ)
    (i : Fin (N.sqrt/d)) (j : Fin (Level.slots N d)) :
    Enclosed (planCost (maxField N)) (Codec.plan.pack (page h N d D u₀ i j)) := by
  apply planFit hn
  have g := largeGrid hn
  obtain ⟨hm,hk⟩ := g.localBound (rowStep h hu i.isLt).2
  have hs : rep N (localSize N d) j.val ≤ grid N := repBound j.isLt
  have ha := (Nat.mul_le_mul_right d (Nat.le_succ i.val)).trans (rowEnd i.isLt).2.2
  have hl : start h d D i ≤ N.sqrt := by
    have hc := (Nat.div_mul_le_self (i.val*d) D).trans ha
    cases h
    · exact hc
    · exact hc
    · exact ha
  have hL := g.room
  exact (g.chartBound hs hm hk hl _).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem family {a b c : ℕ → ℕ} (h : Side) (ha : LogWidth a)
    (hu : ∀ N, 2^32 ≤ N → 0 < c N ∧ c N ≤ a N) :
    Family Codec.indexes (fun N ↦ book h N (a N) (b N) (c N)) := by
  have hh : LogWidth (fun N ↦ N.sqrt/a N) :=
    LogWidth.root.ofBound (fun _ _ ↦ Nat.div_le_self _ _)
  refine ⟨_,BSize.cost hh (BSize.cost (slotCount ha) planSize),fun N hn ↦ ?_⟩
  unfold Codec.indexes Codec.plane book
  apply BSize.tabulate
  intro i
  apply BSize.tabulate
  intro j
  exact pageSize hn h (hu N hn) _ i j

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
