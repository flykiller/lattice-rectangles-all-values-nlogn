import FastPrepBookBound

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

def shelf := Codec.indexes.pair (Codec.indexes.pair Codec.indexes)

noncomputable def books (N d D u : ℕ) :=
  (book .right N d D u,book .left N d D u,book .child N d D u)

theorem measured : Measured shelf :=
  Measured.pair (Measured.pair Charts.indexMeasured Codec.indexes) Codec.indexes

theorem bounded {a b c : ℕ → ℕ} (ha : LogWidth a)
    (hu : ∀ N, 2^32 ≤ N → 0 < c N ∧ c N ≤ a N) :
    BSize.Family shelf (fun N ↦ books N (a N) (b N) (c N)) :=
  (family .right ha hu).pair ((family .left ha hu).pair (family .child ha hu))

theorem length (N d D u : ℕ) :
    (shelf.pack (books N d D u)).length = 3*Charts.indexLen N d+2 := by
  simp only [shelf,books,Codec.pairLength,bookLength]
  omega

theorem space (hn : 2^32 ≤ N) (hs : localSlots N d ≤ 393216*N) (D u : ℕ) :
    (shelf.pack (books N d D u)).length ≤ (3*(51*393216+3)+2)*N := by
  rw [length]
  have := (indexCost hn hs).2
  omega

theorem allBooks (g : Sizes W d' e' u') (r : Pages.Aux.Ready W)
    (hs : ∀ x, localSlots (W.N x) (d' x) ≤ 393216*W.N x) :
    Emits W (fun x ↦ shelf.pack (books (W.N x) (d' x) (e' x) (u' x)))
      (fun x ↦ W.N x*precision (W.N x)) := by
  let t := fun x ↦ Charts.indexTime (W.N x) (d' x)
  apply Emits.rescale (t := fun x ↦ t x+(t x+t x+1)+1) _ (3*(4*393216+5)+2)
  · intro x hn
    have := (indexCost hn (hs x)).1
    have := Nat.le_mul_of_pos_right (W.N x) (precisionPos (W.N x))
    unfold t
    omega
  · let z := fun h x ↦ book h (W.N x) (d' x) (e' x) (u' x)
    exact Emits.join (e := Codec.indexes) (a' := z .right) (emit g r .right) Charts.indexMeasured
      (Emits.join (e := Codec.indexes) (a' := z .left) (emit g r .left)
        Charts.indexMeasured (emit g r .child))

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
