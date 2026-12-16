import FastPrepLiftPile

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

variable {ι : Type} {E : α → ι → ℤ}
variable {v' z' : α → VecZ} {A : α → NodesZ} {b' : α → ℕ}

variable {w' p' : Bool} {C' : α → ChildZ} {T' : α → Level.BankZ}

variable {P' Q' : α → Transfer.Pile} {x' y' : α → ℕ × Transfer.Coeffs}

namespace StackData

theorem eq (a : StackData W P') (h : ∀ x, P' x = Q' x) : StackData W Q' := (funext h) ▸ a

theorem empty (W : World α) : StackData W (fun _ ↦ []) :=
  ⟨Num.const 0,fun _ ↦ (Entry.zero W).eq (fun _ ↦ (nilAt _).symm)⟩

theorem append (a : StackData W P') (b : Entry W x') :
    StackData W (fun x ↦ P' x ++ [x' x]) := by
  refine ⟨(a.length.add (Num.const 1)).eq (by intro; simp),?_⟩
  intro i hi
  exact (Entry.choose (Route.same hi a.length) b (a.get hi)).eq
    (fun x ↦ (appendAt (P' x) (x' x) (i x)).symm)

theorem merge (a : StackData W P') (b : StackData W Q') :
    StackData W (fun x ↦ Transfer.merge (P' x) (Q' x)) := by
  have t := a.length.min b.length
  refine ⟨t.eq (fun x ↦ (mergeLength _ _).symm),?_⟩
  intro i hi
  exact (Entry.choose (Codec.testLt hi t) ((a.get hi).add (b.get hi)) (Entry.zero W)).eq
    (fun x ↦ (mergeAt (P' x) (Q' x) (i x)).symm)

theorem choose {b : α → Prop} [∀ x, Decidable (b x)] (t : Route.Test W b)
    (a : StackData W P') (c : StackData W Q') :
    StackData W (fun x ↦ if b x then P' x else Q' x) := by
  constructor
  · apply (Num.select (p := b) t a.length c.length).eq
    intro x
    split <;> rfl
  · intro i hi
    apply (Entry.choose t (a.get hi) (c.get hi)).eq
    intro x
    split <;> rfl

end StackData
end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
