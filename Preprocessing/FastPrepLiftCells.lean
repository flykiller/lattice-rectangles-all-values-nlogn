import FastPrepLiftSave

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

variable {ι : Type} {E : α → ι → ℤ}
variable {v' z' : α → VecZ} {A : α → NodesZ} {b' : α → ℕ}

variable {w' p' : Bool} {C' : α → ChildZ} {T' : α → Level.BankZ}

variable {P' Q' : α → Transfer.Pile} {x' y' : α → ℕ × Transfer.Coeffs}

variable {R : α → Level.RowZ}

theorem Slot.write (h : Slot W d' e' u' i' j' w') (a : Parent W d' u' C' k)
    (b : Packed W (Codec.pile.array []) R) (p : Bool) :
    Emits W (fun x ↦ Codec.pile.pack ((advance (W.N x) (d' x) (e' x) w' p (C' x)
      (i' x) (R x)).getD (j' x) [])) (fun x ↦ precision (W.N x)) := by
  apply emitPile (k := k+1)
  · intro β U q v
    have t := (h.extend v).cell (a.extend v) (b.extend v).view p
    rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at t
    exact t
  · intro x
    exact Level.rollSize (a.bounded x) _ _ _ _ _ _ _ _ _ _ _ _ _

structure Stage (W : World α) (d D u : α → ℕ) (w : Bool) (C : α → ChildZ) (h : ℕ) : Prop
    extends Sizes W d D u, Node.Inputs W w, Parent W d u C h where
  shelf : Available W d D u

theorem Stage.extend (h : Stage W d' e' u' w' C' k) (v : Extends U W q) :
    Stage U (d' ∘ q) (e' ∘ q) (u' ∘ q) w' (C' ∘ q) k :=
  ⟨h.toSizes.extend v,h.toInputs.extend v,h.toParent.extend v,h.shelf.extend v⟩

theorem Stage.row (h : Stage W d' e' u' w' C' k) (hi : Num W.env i')
    (ht : ∀ x, i' x < (W.N x).sqrt / d' x) (b : Packed W (Codec.pile.array []) R) (p : Bool) :
    Emits W (fun x ↦ Codec.pile.arrayWords
      (advance (W.N x) (d' x) (e' x) w' p (C' x) (i' x) (R x)))
        (fun x ↦ arrTime (Level.slots (W.N x) (d' x)) (precision (W.N x))) := by
  unfold advance Transfer.roll arrTime
  apply Emits.tabulate measurePile (Charts.slots h.toGrid h.down)
  intro β U q j v hj hl
  have t := h.extend v
  have z : Slot U (d' ∘ q) (e' ∘ q) (u' ∘ q) (i' ∘ q) j w' :=
    ⟨t.toSizes,t.toInputs,t.shelf,v.number hi,hj,
      fun y ↦ by rw [v.size]; exact ht _,fun y ↦ by rw [v.size]; exact hl y⟩
  have s := z.write t.toParent (b.extend v) p
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at s
  apply s.eq
  intro y
  have hb : j y < 16*(W.N (q y)).sqrt*localSize (W.N (q y)) (d' (q y)) := hl y
  simp only [advance,Transfer.roll,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    dite_eq_left hb,Option.getD_some,Function.comp_apply]

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
