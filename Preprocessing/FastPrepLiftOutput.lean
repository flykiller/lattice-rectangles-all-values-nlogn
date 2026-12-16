import FastPrepLiftCell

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

def record := Codec.unsigned.pair Codec.vecList

theorem measureRecord : Measured record :=
  Measured.pair (Measured.array FixedWidth.vec.measured 0) Codec.unsigned

theorem measurePile : Measured Codec.pile :=
  Measured.via (Measured.array measureRecord (0,#[])) List.toArray

theorem measureRow : Measured (Codec.pile.array []) := Measured.array measurePile []

theorem measureBank : Measured Codec.bank := Measured.array measureRow #[]

theorem rebuild {v : Transfer.Coeffs} (h : v.size = 94) :
    (Array.ofFn fun i : Transfer.I ↦ v.getD i.val 0) = v := by
  apply Array.ext
  · rw [Array.size_ofFn,h]
  · intro i _ hi
    rw [Array.getElem_ofFn,getAt hi]

theorem Entry.writer (a : Entry W x') (h : ∀ x, (x' x).2.size = 94) :
    Writer W (fun x ↦ record.pack (x' x)) (fun x ↦ precision (W.N x)) := by
  let f := fun x (i : Transfer.I) ↦ (x' x).2.getD i.val 0
  have b := Writer.finite (e := Codec.vec) (f' := f) (t := fun x ↦ precision (W.N x))
    (fun i ↦ (Values.vector (a.data i)).writer)
  have c := (Frame.Fields.single a.size.val).writer.join b
  apply Writer.rescale (t := fun x ↦ 1+(94*precision (W.N x)+2)+1) _ 98
  · intro x _
    have := precisionPos (W.N x)
    omega
  · apply c.eq
    intro x
    unfold f
    rw [rebuild (h x)]
    rfl

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
