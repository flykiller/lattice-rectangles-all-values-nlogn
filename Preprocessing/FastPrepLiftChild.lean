import FastPrepLiftStack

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

structure Parent (W : World α) (d u : α → ℕ) (C : α → ChildZ) (h : ℕ) : Prop
    extends Rules W d u C where
  bounded : ∀ x, Level.ChildBound h (C x)
  data : ∀ {β : Type} {U : World β} {q : β → α} {t r : β → ℕ}, Extends U W q →
    Grid U.env U.N t → Num U.env (u ∘ q) → Num U.env r →
      StackData U (fun y ↦ inheritZ (U.N y) (t y) (r y) (C (q y)))

theorem Parent.extend (a : Parent W d' u' C' k) (v : Extends U W q) :
    Parent U (d' ∘ q) (u' ∘ q) (C' ∘ q) k :=
  ⟨a.toRules.extend v,fun _ ↦ a.bounded _,fun b ↦ a.data (b.trans v)⟩

theorem initialParent (W : World α) :
    Parent W (fun x ↦ Level.width (W.N x) 2) (fun x ↦ Level.width (W.N x) 2)
      (fun _ ↦ Option.none) 0 :=
  ⟨bottom W,fun _ ↦ trivial,fun _ _ _ _ ↦ StackData.empty _⟩

theorem parent (g : Rules W d' u' (fun x ↦ Level.choose (W.N x) (u' x) (d' x) (T' x)))
    (hb : ∀ x, Level.Bounded k (T' x)) (h : Packed W Codec.bank T') :
    Parent W d' u' (fun x ↦ Level.choose (W.N x) (u' x) (d' x) (T' x)) k := by
  refine ⟨g,fun x ↦ Level.chooseBound (hb x) _ _ _,?_⟩
  intro β U q t r v ht hu hr
  have a := StackData.view (Route.readPile (T := fun y ↦ T' (q y)) ht (h.extend v).view hu hr)
  have f := (g.extend v).active
  apply (StackData.choose (b := fun y ↦ (Level.choose (W.N (q y)) (u' (q y)) (d' (q y))
    (T' (q y))).isSome = true) f a (StackData.empty U)).eq
  intro y
  simp only [Function.comp_apply,Level.choose]
  split <;> rfl

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
