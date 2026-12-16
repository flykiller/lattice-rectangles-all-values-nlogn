import FastLedgerButterfly
import FastExactColumn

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
namespace Spectrum
open Line.ZTransform

namespace Job
variable {r : Job}

def safe (r : Job) (k : ℕ) :=
  treeFits k r.bits r.period r.roots r.input r.depth 0 1

theorem subtree (h : r.safe k) (hj : j ≤ r.depth) :
    ∀ a < r.stride j, treeFits k r.bits r.period r.roots r.input j a (r.stride j) := by
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [stride,Nat.sub_self,pow_zero]
    intro a ha
    rw [show a=0 by omega]
    exact h
  | of_succ j hj ih =>
    intro a ha
    rw [half hj] at ha ⊢
    by_cases hlt : a < r.stride (j+1)
    · have h' := ih _ hlt
      rw [treeFits] at h'
      exact h'.1
    · have h' := ih (a-r.stride (j+1)) (by omega)
      rw [treeFits,Nat.sub_add_cancel (by omega : r.stride (j+1) ≤ a)] at h'
      exact h'.2.1

theorem fit (h : r.safe k) (hj : j ≤ r.depth) (hi : i < r.length) :
    Fixed.fits k (load (r.level j) i) := by
  cases j with
  | zero =>
    rw [initial hi]
    have he := subtree h hj i hi
    rwa [treeFits] at he
  | succ j =>
    have hu := subtree h hj (i%r.stride (j+1)) (Nat.mod_lt _ (r.stridePos _))
    rw [treeFits] at hu
    rw [read hi]
    exact hu.2.2 _ (lane hj hi)

theorem bound (h : r.safe k) (hj : j ≤ r.depth) (hc : k ≤ c) (hl : r.length ≤ L) :
    Enclosed (Enclosed.cost L (2^c+2)) (Codec.vecList.pack (r.level j)) := by
  refine Enclosed.arrayD (d:=Codec.vec) 0 (a:=r.level j) ?_ ((count ..).trans_le hl)
  intro i hi
  exact BSize.vecWord (Exact.fromFits (fit h hj (hi.trans_eq (count ..))) hc)

end Job
end Spectrum
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
