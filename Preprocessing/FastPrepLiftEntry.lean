import FastPrepLiftFinish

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

structure Entry (W : World α) (a : α → ℕ × Transfer.Coeffs) : Prop where
  size : Num W.env (fun x ↦ (a x).1)
  data : ∀ i : Transfer.I, V (env W) (fun x ↦ (a x).2.getD i.val 0)

def atPile (a : Transfer.Pile) (i : ℕ) := a.toArray.getD i (0,#[])

structure StackData (W : World α) (a : α → Transfer.Pile) : Prop where
  length : Num W.env (fun x ↦ (a x).length)
  get : ∀ {i : α → ℕ}, Num W.env i → Entry W (fun x ↦ atPile (a x) (i x))

theorem Entry.eq (h : Entry W x') (he : ∀ x, x' x = y' x) : Entry W y' := (funext he) ▸ h

theorem Entry.zero (W : World α) : Entry W (fun _ ↦ (0,#[])) :=
  ⟨Num.const 0,fun _ ↦ V.const _⟩

theorem Entry.choose {b : α → Prop} [∀ x, Decidable (b x)] (t : Route.Test W b)
    (a : Entry W x') (c : Entry W y') :
    Entry W (fun x ↦ if b x then x' x else y' x) := by
  constructor
  · apply (Num.select (p := b) t a.size c.size).eq
    intro x
    split <;> rfl
  · intro i
    apply (V.select (p := b) (scalar t) (a.data i) (c.data i)).eq
    intro x
    split <;> rfl

theorem Entry.add (a : Entry W x') (b : Entry W y') :
    Entry W (fun x ↦ ((x' x).1,Transfer.plus (x' x).2 (y' x).2)) := by
  refine ⟨a.size,fun i ↦ ?_⟩
  apply ((a.data i).add (b.data i)).eq
  intro x
  simp only [Transfer.plus,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left i.isLt,
    Option.getD_some]

theorem StackData.view (h : Codec.pile.view W P') : StackData W P' := by
  have t : (Codec.unsigned.pair Codec.vecList).ArrayView W (fun x ↦ (P' x).toArray) := h
  refine ⟨t.size.eq (by intro; simp),?_⟩
  intro i hi
  have a := t.getD hi (0,#[])
  exact ⟨a.1,fun j ↦ Node.vector (Codec.atIndex (d := Codec.vec) (e := 0)
    a.2 (Num.const j.val) 0)⟩

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
