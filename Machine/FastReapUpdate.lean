import FastReapTrace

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
namespace Reap
open Ledger Ledger.Strand Safe
open Finset Rectangles.Sieve Rectangles.FastSieve Brush
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Pass
variable {ord : Bool} {r : ℕ} {u : ℕ × ℕ} {f : Rectangles.Sieve.Table}

def addr (N i : ℕ) := Harmonic.address N (cursor N i)
def input (N i : ℕ) := Harmonic.right N (cursor N i) % (N+1)

def rhs (N : ℕ) (ord : Bool) (i : ℕ) :=
  let f := state N ord i
  f (addr N i) - (if Order.enabled N (cursor N i) then
    Rectangles.Sieve.factor ord (Harmonic.left N (cursor N i))*f (input N i) else 0)

theorem addrLt (N i : ℕ) : addr N i < N+1 := Harmonic.fits ..
theorem inputLt (N i : ℕ) : input N i < N+1 := Nat.mod_lt _ (Nat.succ_pos N)

theorem destEq (he : Order.enabled N (cursor N i) = true) :
    addr N i = Harmonic.dest N (cursor N i) ∧ input N i = Harmonic.right N (cursor N i) := by
  have ha := (Order.enabledIff.mp he).1
  have hh := Nat.le_mul_of_pos_left (Harmonic.right N (cursor N i))
    (Harmonic.leftPos N (cursor N i))
  exact ⟨Harmonic.atDest ha,Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hh.trans ha.2))⟩

theorem update (ord : Bool) (hi : i < Harmonic.budget N) :
    state N ord (i+1) = Function.update (state N ord i) (addr N i) (rhs N ord i) := by
  funext j
  rw [next ord hi,rhs]
  by_cases he : Order.enabled N (cursor N i) = true
  · obtain ⟨ha,hb⟩ := destEq he
    rw [ite_eq_left he,ite_eq_left he,ha,hb]
    by_cases hj : j = Harmonic.dest N (cursor N i)
    · rw [hj,Function.update_self]
      simp only [change,Order.pair,Harmonic.dest,ite_true]
    · rw [Function.update_of_ne hj]
      exact ite_eq_right hj
  · rw [ite_eq_right he,ite_eq_right he,sub_zero,Function.update_eq_self]

theorem patch (ord : Bool) (hi : i < Harmonic.budget N) :
    Ledger.Group.Patch.applied (Bins.code.pack (Bins.row (N+1) (state N ord i)))
      (Bins.code.pack (Bins.row (N+1) (state N ord (i+1))))
      (Bins.entry (N+1) (addr N i)) (rhs N ord i) := by
  rw [update ord hi]
  exact Bins.atIndex (addrLt ..) _

end Pass
end Reap
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
