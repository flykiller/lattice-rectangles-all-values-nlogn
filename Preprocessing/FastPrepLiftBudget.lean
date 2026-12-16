import FastPrepLiftRun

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

def time (N d : ℕ) := (rowTime N d+4)*(N.sqrt/d+1)+1

theorem slots (hn : 2^32 ≤ N) (hd : d ≤ Level.width N 4) :
    Level.slots N d ≤ 32*N := by
  have ht : localSize N d ≤ 2*N.sqrt := (scaleCap hn hd).trans (capBound N)
  calc
    _ ≤ 16*N.sqrt*(2*N.sqrt) := Nat.mul_le_mul_left _ ht
    _ = 32*(N.sqrt*N.sqrt) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le N)

theorem timeBound (hn : 2^32 ≤ N) (hd : d ≤ Level.width N 4)
    (hs : localSlots N d ≤ 393216*N) :
    time N d ≤ (4*(393216+32)+11)*(N*precision N) := by
  have hr := Charts.rowCount N d
  change N.sqrt/d * Level.slots N d ≤ 393216*N at hs
  have h : (N.sqrt/d+1)*Level.slots N d ≤ (393216+32)*N := by
    rw [Nat.add_mul,one_mul,Nat.add_mul]
    exact Nat.add_le_add hs (slots hn hd)
  have hp := precisionPos N
  have ht := Nat.mul_le_mul (show precision N+3 ≤ 4*precision N by omega) h
  have hq : time N d = (precision N+3)*((N.sqrt/d+1)*Level.slots N d)+5*(N.sqrt/d+1)+1 := by
    unfold time rowTime arrTime
    ring
  rw [show 4*precision N*((393216+32)*N) = 4*(393216+32)*(N*precision N) by ring] at ht
  have := Nat.le_mul_of_pos_right N hp
  rw [hq]
  omega

theorem Stage.emit (h : Stage W d' e' u' w' C' k) (p : Bool)
    (hd : ∀ x, d' x ≤ Level.width (W.N x) 4)
    (hs : ∀ x, localSlots (W.N x) (d' x) ≤ 393216*W.N x) :
    Emits W (fun x ↦ Codec.bank.pack (bank (W.N x) (d' x) (e' x) w' p (C' x)))
      (fun x ↦ W.N x*precision (W.N x)) := by
  have a := (h.sequence p).emit measureRow
  simp only [bankSize] at a
  exact a.rescale (4*(393216+32)+11) (fun x hn ↦ timeBound hn (hd x) (hs x))

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
