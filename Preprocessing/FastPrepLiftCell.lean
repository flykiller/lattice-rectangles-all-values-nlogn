import FastPrepLiftChild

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

noncomputable def advance (N d D : ℕ) (w p : Bool) (C : ChildZ) :=
  Transfer.roll Transfer.line (Direct.bits N) (coeffBits N+2) N d D (localSize N d)
    w p (RadialNode.nodes N) C

theorem Slot.extend (h : Slot W d' e' u' i' j' w') (v : Extends U W q) :
    Slot U (d' ∘ q) (e' ∘ q) (u' ∘ q) (i' ∘ q) (j' ∘ q) w' :=
  ⟨h.toSizes.extend v,h.toInputs.extend v,h.shelf.extend v,v.number h.row,v.number h.col,
    fun y ↦ by rw [v.size]; exact h.rowsBound _,fun y ↦ by rw [v.size]; exact h.colsBound _⟩

theorem Slot.inherited (h : Slot W d' e' u' i' j' w') (a : Parent W d' u' C' k) :
    StackData W (fun x ↦ inheritZ (W.N x) (tag (W.N x) (d' x) (j' x))
      ((i' x+1)*d' x) (C' x)) :=
  a.data (q := id) ⟨fun _ ↦ rfl,fun x ↦ x⟩
    (Scale.sizes h.input h.root h.sample.origin).grid h.prior ((h.row.add (Num.const 1)).mul h.down)

theorem Slot.cell (h : Slot W d' e' u' i' j' w') (a : Parent W d' u' C' k)
    (b : (Codec.pile.array []).view W R) (p : Bool) :
    StackData W (fun x ↦ (advance (W.N x) (d' x) (e' x) w' p (C' x)
      (i' x) (R x)).getD (j' x) []) := by
  have t : Entry W (fun x ↦ (localSize (W.N x) (d' x),
      coeffs (W.N x) (d' x) (e' x) (i' x) (j' x) w' p (C' x))) :=
    ⟨h.sample.multiplier,h.fitted a.toRules p⟩
  have v := (h.inherited a).append t
  have old := StackData.view (Codec.atIndex (d := Codec.pile) (e := []) b h.col [])
  have r := h.row.mul h.down
  apply (StackData.choose (Route.same ((r.div h.up).mul h.up) r) v (old.merge v)).eq
  intro x
  have hj : j' x < 16*(W.N x).sqrt*localSize (W.N x) (d' x) := h.colsBound x
  simp only [advance,Transfer.roll,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    dite_eq_left hj,Option.getD_some,tag,coeffs,values]

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
