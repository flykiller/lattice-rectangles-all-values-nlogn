import FastReapFlags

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
namespace Flags
variable {I J : α → ℕ}

def tape := Bins.output.via (fun N ↦ Bins.result (N+1) (Harmonic.budget N)
  (Harmonic.address N) (addend N))
noncomputable def complete := Brush.complete.both tape

theorem measure : Measured tape := Measured.via Bins.measureOutput _

theorem space : Tapes.LinearSpace tape := by
  refine ⟨7,fun N hn ↦ ?_⟩
  change (Bins.output.pack (Bins.result (N+1) _ _ _)).length ≤ _
  rw [Bins.words]
  omega

theorem inputs (h : Cook.Inputs W) :
    Bins.Inputs W (fun x ↦ W.N x+1) (fun x ↦ Harmonic.budget (W.N x))
      (fun x ↦ Harmonic.address (W.N x)) (fun x ↦ addend (W.N x)) := by
  refine ⟨Harmonic.sizeNum h,Harmonic.visits h,fun _ _ _ ↦ Harmonic.fits ..,?_⟩
  intro β U q i v hi hl
  have hc := Harmonic.numbers (h.extend v) hi (fun y ↦ by rw [v.size];exact hl y)
  have he := hc.guard.both ((Terms.Flag.lt (Num.const 1) hc.a).both
    (Terms.Flag.lt (Num.const 1) hc.b))
  have hz : Num U.env (fun y ↦ Harmonic.address (U.N y) (i y)) ∧
      Z U.env (fun y ↦ addend (U.N y) (i y)) := ⟨hc.j,he.val⟩
  rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at hz
  exact hz

theorem total (h : Cook.Inputs W) : Issued.Total W tape := by
  refine Issued.total (inputs h).run 18 ?_
  intro x hn
  rw [Bins.cost,Ledger.Group.Patch.fee]
  have := Harmonic.work (W.N x)
  have := Nat.le_mul_of_pos_right (W.N x) (precisionPos (W.N x))
  omega

theorem assembled : Arena.Recipe complete :=
  Issued.chain Brush.assembled measure space (fun h _ ↦ total h)

theorem read (u : Tapes.Present W complete) (hi : Num W.env I)
    (hu : ∀ x, I x ≤ W.N x) : Terms.Flag W (fun x ↦ isPrime (I x) = true) := by
  have ht := Bins.read (p:=fun x ↦ W.N x+1) (n:=fun x ↦ Harmonic.budget (W.N x))
    (addr:=fun x ↦ Harmonic.address (W.N x)) (f:=fun x ↦ addend (W.N x))
    u.split.2 hi (fun x ↦ Nat.lt_succ_of_le (hu x))
  have hz : Terms.Flag W (fun x ↦ tally (W.N x) (I x) = 0) := ht.equal (Z.const 0)
  exact ((Terms.Flag.lt (Num.const 1) hi).both hz).eq (fun x ↦ (prime (hu x)).symm)

theorem enabled (h : Cook.Inputs W) (u : Tapes.Present W complete)
    (z : Harmonic.Computed W I) : Terms.Flag W (fun x ↦ Order.enabled (W.N x) (I x) = true) := by
  have hg := read u (z.a.mod (Harmonic.sizeNum h)) (fun _ ↦ Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))
  apply (z.guard.both hg).eq
  intro x
  rw [Order.enabled,Bool.and_eq_true,decide_eq_true_eq]
  apply and_congr_right
  intro ha
  have hl := (Harmonic.leftLe _ _).trans ha.2
  rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hl)]

end Flags
end Reap
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
