import FastReapAnswers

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
namespace Answers
variable {I J : α → ℕ}

theorem baseline {f : α → ℤ} (h : Z W.env f) :
    Z W.env (fun x ↦ Rectangles.baseline (f x)) := by
  have ha := h.sub (Z.const 1)
  have hb := ((Z.const 2).mul h).sub (Z.const 1)
  exact ((((h.mul ha).mul ha).mul hb)).div (Z.const 6)

theorem compute (u : Tapes.Present W Prefix.solved) (hi : Num W.env I)
    (hu : ∀ x, I x < W.N x) : Z W.env (fun x ↦ atIndex (W.N x) (I x)) := by
  have z := (hi.add (Num.const 1)).val
  have hh := Prefix.read u hi (fun x ↦ (hu x).le)
  have a := (z.mul z).mul (hh .x0)
  have b := ((Z.const 2).mul z).mul (hh .x1)
  have c := z.mul (hh .y0)
  have g := (baseline z).add ((((a.sub b).add (hh .x2)).add c).sub (hh .y1))
  simp only [atIndex,Rectangles.assemble,Nat.add_sub_cancel]
  exact g

theorem measure : Measured tape := Measured.via Bins.measure _
theorem length (N : ℕ) : (tape.pack N).length = N+N+1 := Bins.len ..

theorem space : Tapes.LinearSpace tape := by
  refine ⟨3,fun N hn ↦ ?_⟩
  rw [length]
  omega

theorem write (h : Cook.Inputs W) (u : Tapes.Present W Prefix.solved) : Issued.Total W tape := by
  refine Issued.total (Vector.write (S:=id) (a':=atIndex) h.input
    (fun v hi hu ↦ compute (u.extend v) hi hu)) 5 ?_
  intro x hn
  change 4*(W.N x)+1 ≤ _
  have := Nat.le_mul_of_pos_right (W.N x) (precisionPos (W.N x))
  omega

theorem assembled : Arena.Recipe solved :=
  Issued.chain Prefix.assembled measure space (fun h a ↦ write h a)

theorem checked : Arena.Recipe solved ∧
    ∀ N, 2^32 ≤ N → array N = Signal.run N ∧ ∀ i < N,
      atIndex N i = ((Rectangles.Geometry.rectangles (i+1)).card : ℤ) ∧
      |atIndex N i| < 2^(8*precision N+6) :=
  ⟨assembled,fun _ hn ↦ ⟨eq hn,fun _ hi ↦ ⟨correct hn hi,bits hn hi⟩⟩⟩

end Answers
end Reap
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
