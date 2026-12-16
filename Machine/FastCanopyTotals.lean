import FastCanopyVectorBins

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
namespace Canopy
open Ledger Ledger.Strand Safe
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Totals
open Line.ZTransform (shrink)
variable {g : ℕ} {S : α → ℕ}

def sample (g N : ℕ) := Signal.samples N g (Signal.tables N g)
def table (g : ℕ) := VectorBins.code.via (fun N ↦
  VectorBins.output (grid N) (slots N) (addr N) (contribution N (Active.body g N)))
def ticks (N : ℕ) := VectorBins.time (grid N) (slots N)

theorem measure (g : ℕ) : Measured (table g) := Measured.via VectorBins.measure _

theorem space (g : ℕ) : Tapes.LinearSpace (table g) := by
  refine ⟨23,fun N hn ↦ ?_⟩
  have he := (gridBounds N (by omega)).2.1
  change (VectorBins.code.pack (VectorBins.output _ _ _ _)).length ≤ _
  rw [VectorBins.words]
  omega

theorem cost (hn : 2^32 ≤ N) : ticks N ≤ 393317*(N*precision N) := by
  have ha := slotsBound (N:=N) (by omega)
  have he := (gridBounds N (by omega)).2.1
  have := Nat.le_mul_of_pos_right N (precisionPos N)
  rw [ticks,VectorBins.cost]
  omega

theorem issue (h : Evaluates W (Active.body g)) :
    Issued W (fun x ↦ (table g).pack (W.N x)) (fun x ↦ ticks (W.N x)) :=
  VectorBins.run (p:=fun x ↦ grid (W.N x)) (n:=fun x ↦ slots (W.N x))
    (A:=fun x ↦ addr (W.N x)) (f:=fun x ↦ contribution (W.N x) (Active.body g (W.N x)))
    (h.inputs false) (h.inputs true)

theorem read (h : Cook.Inputs W) (a : Tapes.Present W (table g))
    (hs : Num W.env S) (hl : ∀ x, S x < grid (W.N x)) :
    V W.env (fun x ↦ Line.ZTransform.load (sample g (W.N x)) (S x)) := by
  have he := VectorBins.read (p:=fun x ↦ grid (W.N x)) (n:=fun x ↦ slots (W.N x))
    (A:=fun x ↦ addr (W.N x)) (f:=fun x ↦ contribution (W.N x) (Active.body g (W.N x)))
    a hs hl
  refine (he.shrink (Active.slackShift h).val).eq ?_
  intro x
  exact (sampleEq (by have := h.large x;omega) g _ (hl x)).symm

noncomputable def solved := Fine.solved.both (table Signal.accuracy)

theorem recipe : Arena.Recipe solved :=
  Issued.chain Fine.recipe (measure _) (space _) (fun h a ↦
    Issued.total (issue (Active.full h a)) 393317 (fun _ hx ↦ cost hx))

end Totals
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
