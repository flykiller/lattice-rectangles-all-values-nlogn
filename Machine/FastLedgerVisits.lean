import FastLedgerMass
import SparseIndices
import FastPrimeSearch
import Omission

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
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
variable {r l e' d' : ℕ} {u : Shape}

theorem cutSquare (N : ℕ) : 4*N.sqrt * (4*N.sqrt) ≤ 16*N := by
  calc
    _ = 16*(N.sqrt*N.sqrt) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le _)

theorem harmonic (hn : 2^32 ≤ N) :
    ∑ d ∈ Icc 1 (4*N.sqrt), 4*N.sqrt/d ≤ 2*(4*N.sqrt)*precision N := by
  let m := 4*N.sqrt
  have hp := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hm : 0 < m := by unfold m;omega
  have hr : 8 ≤ N.sqrt := Nat.le_sqrt.mpr (by omega)
  have hc : 2*m ≤ N := by
    have := Nat.mul_le_mul_right N.sqrt hr
    have := Nat.sqrt_le N
    unfold m;omega
  have ht := (floorSum m).trans
    (mul_le_mul_of_nonneg_left (Counts.harmonicBound hm) (by positivity))
  have hb : Real.log (2*(m:ℝ)) ≤ precision N :=
    (Real.log_le_log (by positivity) (show 2*(m:ℝ) ≤ N by exact_mod_cast hc)).trans
      (Analysis.logN (by omega))
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine ht.trans ?_
  have h := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (2:ℝ)*m)
  change _ ≤ ((2*m*precision N:ℕ):ℝ)
  push_cast
  linarith only [h]

theorem visits (hn : 2^32 ≤ N) : Sparse.visits N.sqrt ≤ 32*N*precision N := by
  refine (Sparse.visitBound _).trans ((Nat.mul_le_mul_left _ (harmonic hn)).trans ?_)
  calc
    _ = 2*(4*N.sqrt*(4*N.sqrt))*precision N := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 2 (cutSquare N)).trans_eq (by ring))

theorem scatter (hn : 2^32 ≤ N) : Poles.distribution N.sqrt ≤ 64*N*precision N := by
  apply (Nat.le_add_left _ _).trans
    ((totalIndexBound _).trans ((Nat.mul_le_mul_left _ (harmonic hn)).trans ?_))
  calc
    _ = 4*(4*N.sqrt*(4*N.sqrt))*precision N := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 4 (cutSquare N)).trans_eq (by ring))

theorem tests (N : ℕ) :
    ∑ p ∈ (range (4*N.sqrt+1)).filter Nat.Prime, (Machine.OddAxis.search p).2 ≤ 32*N := by
  apply (Machine.OddAxis.allSearches _).trans
  rw [pow_two]
  exact (Nat.mul_le_mul_left 2 (cutSquare N)).trans_eq (by ring)
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
