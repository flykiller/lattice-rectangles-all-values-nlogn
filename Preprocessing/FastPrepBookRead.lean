import FastPrepBookSet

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

def Available (W : World α) (d' e' u' : α → ℕ) :=
  Packed W shelf (fun x ↦ books (W.N x) (d' x) (e' x) (u' x))

theorem Available.extend (s : Available W d' e' u') (v : Extends U W q) :
    Available U (d' ∘ q) (e' ∘ q) (u' ∘ q) := by
  unfold Available at *
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size]
  exact s.extend v

theorem Available.index (s : Available W d' e' u') (h : Side) :
    Packed W Codec.indexes (fun x ↦ book h (W.N x) (d' x) (e' x) (u' x)) := by
  unfold Available shelf at s
  cases h
  · exact s.split.1
  · exact s.split.2.split.1
  · exact s.split.2.split.2

theorem Available.read (s : Available W d' e' u') (h : Side)
    (hi : Num W.env i') (hj : Num W.env j') (ht : ∀ x, i' x < (W.N x).sqrt / d' x)
    (hs : ∀ x, j' x < Level.slots (W.N x) (d' x)) :
    Codec.plan.view W (fun x ↦ page h (W.N x) (d' x) (e' x) (u' x) (i' x) (j' x)) := by
  have a := s.index h
  unfold book Codec.indexes Codec.plane at a
  exact ((a.tab hi ht).tab hj hs).view

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
