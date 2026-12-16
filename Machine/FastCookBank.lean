import FastCookDigits

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Cook
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
open Safe Panel
variable {g : ℕ} {B I J : α → ℕ}

def bankData (g N : ℕ) := Panel.makeBank N (bankBits g N)
def bank (g : ℕ) := Codec.points.via (bankData g)

theorem bankBound (g : ℕ) : Tapes.Bound (bank g) := by
  apply Tapes.Bound.ofFamily (k:=24) Assembly.measurePoints (Panel.bankBound (bankLinear g))
  intro N hn
  rw [Panel.bankLength]
  have := (gridBounds N (by omega)).2.1
  unfold bankSizeWords arrLen
  omega

theorem magSize (N g : ℕ) : (bankData g N).magnitudes.size = 2*N+1 := Array.size_ofFn
theorem rotSize (N g : ℕ) : (bankData g N).rotations.size = grid N := Array.size_ofFn

theorem magColumn (h : Cook.Inputs W) (g : ℕ) :
    Writer W (fun x ↦ Codec.vecList.pack (bankData g (W.N x)).magnitudes)
      (fun x ↦ (precision (W.N x)+3)*(bankData g (W.N x)).magnitudes.size+1) := by
  apply Writer.vectors (A:=fun N ↦ (bankData g N).magnitudes)
    ((((Num.const 2).mul h.input).add (Num.const 1)).eq (fun x ↦ (magSize ..).symm))
  intro β U q i v hi ht
  have hh := h.extend v
  apply ((hh.radialAt (number hi)).eval _ (scalar (hh.storedUnit g).val)).eq
  intro y
  exact (Single.columnEq _ _ _ ((ht y).trans_eq (magSize ..))).symm

theorem rotColumn (h : Cook.Inputs W) (g : ℕ) :
    Writer W (fun x ↦ Codec.vecList.pack (bankData g (W.N x)).rotations)
      (fun x ↦ (precision (W.N x)+3)*(bankData g (W.N x)).rotations.size+1) := by
  apply Writer.vectors (A:=fun N ↦ (bankData g N).rotations)
    (h.modulus.eq (fun x ↦ (rotSize ..).symm))
  intro β U q i v hi ht
  have hh := h.extend v
  apply ((hh.phaseAt (number hi)).eval _ (scalar (hh.storedUnit g).val)).eq
  intro y
  exact (Single.columnEq _ _ _ ((ht y).trans_eq (rotSize ..))).symm

theorem costBank (hn : 2^32 ≤ N) (g : ℕ) :
    (precision N+3)*(bankData g N).magnitudes.size+1+
    ((precision N+3)*(bankData g N).rotations.size+1)+1 ≤ 31*N*precision N := by
  rw [magSize,rotSize]
  have hp := precisionPos N
  have h := (gridBounds N (by omega)).2.1
  have he := Nat.mul_le_mul (show precision N+3 ≤ 4*precision N by omega)
    (show 2*N+1+grid N ≤ 7*N by omega)
  nlinarith only [he,Nat.le_mul_of_pos_right N hp,hn]

theorem makeBank (h : Cook.Inputs W) (g : ℕ) : Tapes.Makes W (bank g) := by
  apply Emits.rescale (k:=31)
    ((magColumn h g).join (rotColumn h g)).emit
  intro x hn
  rw [← Nat.mul_assoc]
  exact costBank hn _
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
