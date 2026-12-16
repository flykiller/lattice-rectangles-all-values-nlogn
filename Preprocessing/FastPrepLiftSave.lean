import FastPrepLiftOutput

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

variable {R : α → Level.RowZ}

theorem emitPile (h : ∀ {β : Type} {U : World β} {q : β → α}, Extends U W q →
    StackData U (fun y ↦ P' (q y))) (hb : ∀ x, Level.Sized k (P' x)) :
    Emits W (fun x ↦ Codec.pile.pack (P' x)) (fun x ↦ precision (W.N x)) := by
  let A := fun x ↦ (P' x).toArray
  have a := h (q := id) (U := W) ⟨fun _ ↦ rfl,fun x ↦ x⟩
  have t : Num W.env (countOf A) := a.length.eq (by intro; simp [A,countOf])
  apply Emits.rescale (t := fun x ↦ (precision (W.N x)+3)*(A x).size+1) _ (4*k+1)
  · intro x _
    have hs : (A x).size ≤ k := by simpa only [A,List.size_toArray] using (hb x).1
    have := precisionPos (W.N x)
    have ht := Nat.mul_le_mul (show precision (W.N x)+3 ≤ 4*precision (W.N x) by omega) hs
    rw [Nat.mul_comm _ k,← Nat.mul_assoc,Nat.mul_comm k 4] at ht
    rw [Nat.add_mul (4*k) 1]
    omega
  · apply Emits.regular (A := A) (t := fun x ↦ precision (W.N x)) measureRecord t
    intro β U q i v hi ht
    have g : Entry U (fun y ↦ (A (q y))[i y]'(ht y)) :=
      ((h v).get hi).eq (fun y ↦ getAt (ht y) _)
    rw [← show (fun y ↦ precision (U.N y)) = (fun y ↦ precision (W.N (q y))) from
      funext (fun y ↦ congrArg _ (v.size y))]
    apply Writer.emit
    apply g.writer
    intro y
    apply (hb (q y)).2
    exact List.mem_toArray.mp (Array.getElem_mem (ht y))

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
