import FastBrushThird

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
namespace Brush
open Ledger Ledger.Strand Safe
open Poles Finset Spread Spread.TwoPass
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Harmonic
open Line.ZTransform (load)
variable {I J : α → ℕ} {g m' r b : ℕ}

def budget (N : ℕ) := (precision N+1)*N
def base (N i : ℕ) := 2^(i/N)
def width (N i : ℕ) := N/base N i
def left (N i : ℕ) := base N i+(i%N)/width N i
def right (N i : ℕ) := (i%N)%width N i+1
def dest (N i : ℕ) := left N i*right N i
def active (N i : ℕ) := left N i < 2*base N i ∧ dest N i ≤ N
instance (N i : ℕ) : Decidable (active N i) := by unfold active;infer_instance

theorem work (N : ℕ) : budget N ≤ 2*(N*precision N) := by
  have := Nat.le_mul_of_pos_right N (precisionPos N)
  rw [budget,Nat.add_mul,one_mul,mul_comm (precision N)]
  omega

theorem height (hn : 0 < N) (hi : i < budget N) : i/N ≤ precision N :=
  Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hn).mpr hi)

theorem basePos (N i : ℕ) : 0 < base N i := pow_pos (by decide) _
theorem leftPos (N i : ℕ) : 0 < left N i := Nat.add_pos_left (basePos N i) _
theorem rightPos (N i : ℕ) : 0 < right N i := Nat.succ_pos _
theorem destPos (N i : ℕ) : 0 < dest N i := Nat.mul_pos (leftPos ..) (rightPos ..)
theorem leftLe (N i : ℕ) : left N i ≤ dest N i := Nat.le_mul_of_pos_right _ (rightPos ..)

theorem level (hi : active N i) : Nat.log 2 (left N i) = i/N := by
  refine Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right (base N i) _) ?_
  rw [pow_succ']
  exact hi.1

theorem split (hi : active N i) :
    N*(i/N)+((N/2^(Nat.log 2 (left N i)))*(left N i-2^(Nat.log 2 (left N i))) +
      (right N i-1)) = i := by
  rw [level hi]
  change N*(i/N)+(width N i*(base N i+(i%N)/width N i-base N i) +
    ((i%N)%width N i+1-1))=i
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel,Nat.div_add_mod,Nat.div_add_mod]

theorem unique (hi : active N i) (hj : active N j) (ha : left N i = left N j)
    (hb : right N i = right N j) : i = j := by
  have he := split hi
  rw [← level hi,ha,hb,level hj] at he
  rw [← he]
  simpa only [level hj] using split hj

end Harmonic
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
