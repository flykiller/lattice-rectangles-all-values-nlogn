import FastPrepLiftSpace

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

variable {C : ChildZ} {w₀ p₀ : Bool}

theorem rowCount (hi : i < (bank N d D w₀ p₀ C).size) :
    ((bank N d D w₀ p₀ C).getD i #[]).size ≤ Level.slots N d := by
  rw [bankSize] at hi
  rw [bankEq]
  cases i with
  | zero =>
    rw [scanZero]
    exact Nat.zero_le _
  | succ i =>
    rw [scanNext _ _ (by omega : i+1 ≤ N.sqrt/d)]
    simp only [advance,Transfer.roll,Array.size_ofFn,Level.slots,le_refl]

def bankLimit := 1634*(393216+32)+5

theorem lengthBound (hn : 2^32 ≤ N) (hd : d ≤ Level.width N 4)
    (hs : localSlots N d ≤ 393216*N) :
    arrLen (N.sqrt/d+1) (arrLen (Level.slots N d) 1633) ≤ bankLimit*N := by
  have hr := Charts.rowCount N d
  change N.sqrt/d * Level.slots N d ≤ 393216*N at hs
  have h : (N.sqrt/d+1)*Level.slots N d ≤ (393216+32)*N := by
    rw [Nat.add_mul,one_mul,Nat.add_mul]
    exact Nat.add_le_add hs (slots hn hd)
  have he : arrLen (N.sqrt/d+1) (arrLen (Level.slots N d) 1633) =
      1634*((N.sqrt/d+1)*Level.slots N d)+2*(N.sqrt/d+1)+1 := by unfold arrLen; ring
  rw [he,bankLimit]
  omega

theorem bankSpace (hn : 2^32 ≤ N) (hd : d ≤ Level.width N 4)
    (hs : localSlots N d ≤ 393216*N) (ht : Level.Bounded k (bank N d D w₀ p₀ C))
    (hk : k ≤ 3) :
    (Codec.bank.pack (bank N d D w₀ p₀ C)).length ≤ bankLimit*N := by
  apply le_trans _ (lengthBound hn hd hs)
  apply arraySpace (e := Codec.pile.array []) (A := bank N d D w₀ p₀ C) #[] (bankSize ..).le
  exact fun i hi ↦ rowSpace (ht i) hk (rowCount hi)

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
