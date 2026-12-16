import FastReapPart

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
namespace Prefix
variable {I J : α → ℕ}

def array (b : Slot) (N : ℕ) := Bins.row (N+1) (value b N)
def tape (b : Slot) := Bins.code.via (array b)

theorem measure (b : Slot) : Measured (tape b) := Measured.via Bins.measure _
theorem space (b : Slot) : Tapes.LinearSpace (tape b) := by
  refine ⟨5,fun N hn ↦ ?_⟩
  change (Bins.code.pack (array b N)).length ≤ _
  rw [array,Bins.len]
  omega

theorem get (b : Slot) (hi : i < N+1) : (array b N).getD i 0 = value b N i := by
  simp only [array,Bins.row,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hi,
    Option.getD_some]

theorem term (h : Cook.Inputs W) (u : Tapes.Present W Pass.solved) (b : Slot)
    (hi : Num W.env I) (hl : ∀ x, 0 < I x) (hu : ∀ x, I x ≤ W.N x) :
    Z W.env (fun x ↦ newValue (I x) (xVal (W.N x) (I x)) (yVal (W.N x) (I x)) b) := by
  have hx := xRead h u hi hl hu
  have hy := yRead h u hi hl hu
  cases b
  · exact hx
  · exact hi.val.mul hx
  · exact (hi.val.mul hi.val).mul hx
  · exact hy
  · exact hi.val.mul hy

theorem step (h : Cook.Inputs W) (u : Tapes.Present W Pass.solved) (b : Slot)
    (hi : Num W.env I) (hl : ∀ x, I x+1 < W.N x+1)
    (g : Z W.env (fun x ↦ (array b (W.N x)).getD (I x) 0)) :
    Z W.env (fun x ↦ (array b (W.N x)).getD (I x+1) 0) := by
  have hv := term h u b (hi.add (Num.const 1)) (fun _ ↦ Nat.succ_pos _)
    (fun x ↦ Nat.le_of_lt_succ (hl x))
  refine (g.add hv).eq ?_
  intro x
  rw [get b (hl x),advance,get b (Nat.lt_of_succ_lt (hl x))]

theorem issue (h : Cook.Inputs W) (u : Tapes.Present W Pass.solved) (b : Slot) :
    Issued.Total W (tape b) := by
  refine Issued.total (Brush.Stream.emit (k:=11) (A:=fun x ↦ array b (W.N x))
    (Harmonic.sizeNum h) (fun _ ↦ Array.size_ofFn) ?_ ?_ ?_) 11 ?_
  · intro x hn i hi
    rw [get _ hi]
    exact bits b hn (Nat.le_of_lt_succ hi)
  · refine (Z.const 0).eq ?_
    intro x
    rw [get b (Nat.succ_pos _),initial]
  · intro β U q i v hi hl g
    have he : U.N = (fun y ↦ W.N (q y)) := funext v.size
    have hh := step (h.extend v) (u.extend v) b hi (fun y ↦ by rw [he];exact hl y)
      (by rw [he];exact g)
    rw [he] at hh
    exact hh
  · intro x hn
    have := Nat.le_mul_of_pos_right (W.N x) (precisionPos (W.N x))
    omega

end Prefix
end Reap
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
