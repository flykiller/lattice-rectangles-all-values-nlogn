import FastPrepPlanThree
import FastLevelIndex

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 195000
attribute [local irreducible] Level.prepare Level.width Transfer.rep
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

def indexLen (N d : ℕ) := arrLen (N.sqrt/d) (arrLen (Level.slots N d) 50)

def length (N : ℕ) :=
  indexLen N (Level.width N 4)+(indexLen N (Level.width N 3)+indexLen N (Level.width N 2)+1)+1

theorem fixedTab {e : Codec γ} {f' : Fin k → γ}
    (h : ∀ i, (e.pack (f' i)).length = b) :
    (e.arrayWords (Array.ofFn f')).length = arrLen k b := by
  rw [(UniformWidth.ofFn h).length,Array.size_ofFn,arrLen]

theorem singleLength (N d D : ℕ) (T : Box.Store) :
    (Codec.indexes.pack (Level.index N d D T)).length = indexLen N d := by
  unfold Level.index indexLen
  apply fixedTab (e := Codec.plan.array (.flat .empty))
  intro i
  exact fixedTab (e := Codec.plan) (fun _ ↦ planWidth _)

theorem triple (N : ℕ) (T : Box.Store) :
    (Codec.indices.pack (Level.precompute N T)).length = length N := by
  change ((Codec.indexes.pair (Codec.indexes.pair Codec.indexes)).pack
    ((Level.precompute N T).high,(Level.precompute N T).mid,(Level.precompute N T).low)).length = _
  rw [Codec.pairLength,Codec.pairLength]
  simp only [Level.precompute,singleLength,length]

theorem sameLength (N : ℕ) (w p : Bool) :
    (Codec.indices.pack (queryTree w p N).plans).length = length N :=
  triple N (table N)

theorem sizeEq (N d : ℕ) : indexLen N d = 51*localSlots N d + 2*(N.sqrt/d)+1 := by
  change arrLen (N.sqrt/d) (arrLen (Level.slots N d) 50) = 51*((N.sqrt/d)*Level.slots N d)+2*(N.sqrt/d)+1
  unfold arrLen
  ring

theorem timeEq (N d : ℕ) :
    indexTime N d = (precision N+3)*localSlots N d + 4*(N.sqrt/d)+1 := by
  change arrTime (N.sqrt/d) (arrTime (Level.slots N d) (precision N)) = (precision N+3)*((N.sqrt/d)*Level.slots N d)+4*(N.sqrt/d)+1
  unfold arrTime
  ring

end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
