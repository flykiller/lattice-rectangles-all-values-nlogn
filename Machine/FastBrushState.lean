import FastBrushIndex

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
namespace Chunk
variable {d' r b u : ℕ}

noncomputable def piece (N : ℕ) (ord : Bool) (z : Source) (k : ℤ) (j : ℕ) :=
  TwoPass.termAt (MainFFT.len N) (bitsIn N) (wideWidth N) (Transfer.packet N (Exact.row N ord) z) k j

noncomputable def row (N : ℕ) (ord : Bool) (i j : ℕ) : VecZ :=
  if live N i then ∑ k ∈ Spread.nodes (wideWidth N), piece N ord (source N i) k j else 0

noncomputable def stage (N : ℕ) (ord : Bool) (b j : ℕ) :=
  ∑ i ∈ range (b*length N), row N ord i j

theorem initial (N : ℕ) (ord : Bool) (j : ℕ) : stage N ord 0 j = 0 := by simp [stage]

theorem final (hn : 2 ≤ N) (ord : Bool) (hj : j < MainFFT.len N) :
    stage N ord (rounds N) j =
      Line.ZTransform.load (TwoPass.raw N (bitsIn N) (Transfer.packet N (Exact.row N ord))).data j := by
  rw [(scatterSpec N _ _).2.2 _ hj]
  exact reindex hn (fun z ↦ ∑ k ∈ Spread.nodes (wideWidth N), piece N ord z k j)

theorem subset (hn : 2 ≤ N) (ord : Bool) (hb : b ≤ rounds N) (j : ℕ) :
    stage N ord b j =
      Exact.keptBucket N ord j (fun z _ ↦ decide (position N z < b*length N)) := by
  rw [Exact.keptBucket,← reindex hn]
  have hl : b*length N ≤ total N := Nat.mul_le_mul_right _ hb
  let f := fun i ↦ if i < b*length N then row N ord i j else 0
  calc
    _ = ∑ i ∈ range (b*length N), f i :=
      (sum_ite_of_true (p:=fun i ↦ i < b*length N) (fun _ hi ↦ mem_range.mp hi)
        (fun i ↦ row N ord i j) (fun _ ↦ 0)).symm
    _ = ∑ i ∈ range (total N), f i := sum_subset (range_mono hl) (fun i _ hi ↦
      ite_eq_right (mt mem_range.mpr hi))
    _ = _ := by
      refine sum_congr rfl ?_
      intro i _
      by_cases ha : live N i
      · simp only [f,row,ha,ite_true,inverse ha,decide_eq_true_eq,sum_ite_irrel,sum_const_zero,piece]
      · simp [f,row,ha]

theorem bounded (hn : 2^32 ≤ N) (ord : Bool) (hb : b ≤ rounds N) (j : ℕ) :
    Fixed.fits (113*precision N+1642) (stage N ord b j) := by
  rw [subset (by omega) ord hb j]
  exact Exact.partialFits hn ord _ _

end Chunk
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
