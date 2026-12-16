import FastReapVector

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 112000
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
variable {I J : α → ℕ}
open Ledger.Group

def tape (ord : Bool) := Bins.output.via (fun N ↦
  (Harmonic.budget N,column N ord (Harmonic.budget N)))
def both := (tape false).both (tape true)
noncomputable def solved := Flags.complete.both both

theorem measure (ord : Bool) : Measured (tape ord) := Measured.via Bins.measureOutput _
theorem space (ord : Bool) : Tapes.LinearSpace (tape ord) := by
  refine ⟨7,fun N hn ↦ ?_⟩
  change ((Codec.unsigned.pair Bins.code).pack
    (Harmonic.budget N,column N ord (Harmonic.budget N))).length ≤ _
  rw [Codec.pairLength,column,Bins.len,FixedWidth.unsigned]
  omega

theorem start (h : Cook.Inputs W) (u : Tapes.Present W Flags.complete) (ord : Bool) :
    Writer W (fun x ↦ Bins.code.pack (column (W.N x) ord 0))
      (fun x ↦ 4*(W.N x+1)+1) := by
  have hn := Harmonic.sizeNum h
  have hw := Vector.write (S:=fun N ↦ N+1) (a':=fun N ↦ Brush.estimates N ord) hn
    (fun v hi _ ↦ Brush.read (u.split.1.extend v) hi ord)
  have ht := hw.writer (Vector.length (S:=fun N ↦ N+1) (fun N ↦ Brush.estimates N ord) hn)
  simp only [column,beginAt]
  exact ht

theorem issue (h : Cook.Inputs W) (u : Tapes.Present W Flags.complete) (ord : Bool) :
    Issued.Total W (tape ord) := by
  refine Issued.total ((plan h u ord).issue (start h u ord)) 18 ?_
  intro x hn
  have := Harmonic.work (W.N x)
  have := Nat.le_mul_of_pos_right (W.N x) (precisionPos (W.N x))
  rw [Patch.fee]
  omega

theorem assembled : Arena.Recipe solved :=
  Issued.chain Flags.assembled (Measured.pair (measure true) _) ((space false).both (space true))
    (fun h a ↦ Issued.Total.both (issue h a false) (measure false) (issue h a true))

theorem present (u : Tapes.Present W solved) (ord : Bool) :
    Tapes.Present W (tape ord) := by
  cases ord
  · exact u.split.2.split.1
  · exact u.split.2.split.2

theorem read (h : Cook.Inputs W) (u : Tapes.Present W solved) (ord : Bool) (hi : Num W.env I)
    (hl : ∀ x, 0 < I x) (hu : ∀ x, I x ≤ W.N x) :
    Z W.env (fun x ↦ Rectangles.primitive (W.N x) ord (I x)) := by
  have ha : Packed W Bins.output
      (fun x ↦ (Harmonic.budget (W.N x),column (W.N x) ord (Harmonic.budget (W.N x)))) :=
    present u ord
  have hz := fetch (I:=fun x ↦ Harmonic.budget (W.N x)) (ord:=ord) ha.split.2 hi
    (fun x ↦ Nat.lt_succ_of_le (hu x))
  exact hz.eq (fun x ↦ recovered (h.large x) ord (hl x) (hu x))

end Pass
end Reap
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
