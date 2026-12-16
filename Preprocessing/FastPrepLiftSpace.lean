import FastPrepLiftBudget

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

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

variable {K H : ℕ} {e : Codec γ}

theorem arraySpace {A : Array γ} (z : γ) (hs : A.size ≤ K)
    (h : ∀ i, i < A.size → (e.pack (A.getD i z)).length ≤ H) :
    (e.arrayWords A).length ≤ arrLen K H := by
  have t : ∀ y ∈ A.toList, (e.pack y).length ≤ H := by
    intro y hy
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hy
    have hu : i < A.size := by simpa only [Array.length_toList] using hi
    rw [Array.getElem_toList] at he
    rw [← he,← getAt hu z]
    exact h i hu
  have hb := Pages.flatLength t
  rw [Array.length_toList] at hb
  rw [Codec.arrayLength,arrLen]
  exact Nat.succ_le_succ (Nat.add_le_add hs (hb.trans (Nat.mul_le_mul_right _ hs)))

theorem recordSize {x : ℕ × Transfer.Coeffs} (h : x.2.size = 94) :
    (record.pack x).length = 285 := by
  rw [record,Codec.pairLength]
  change 1 + (Codec.vec.arrayWords x.2).length + 1 = 285
  rw [FixedWidth.vec.length,h]

theorem pileSpace {p : Transfer.Pile} (h : Level.Sized k p) (hk : k ≤ 3) :
    (Codec.pile.pack p).length ≤ 1633 := by
  have u : UniformWidth record p.toArray 285 := by
    intro i hi
    exact recordSize (h.2 _ (List.mem_toArray.mp (Array.getElem_mem hi)))
  change (record.arrayWords p.toArray).length ≤ 1633
  rw [u.length,List.size_toArray]
  have := h.1
  omega

theorem rowSpace {r : Level.RowZ} (h : ∀ i, Level.Sized k (r.getD i [])) (hk : k ≤ 3)
    (hr : r.size ≤ K) :
    (Codec.pile.arrayWords r).length ≤ arrLen K 1633 :=
  arraySpace [] hr (fun i _ ↦ pileSpace (h i) hk)

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
