import FastBrushByGcd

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

namespace Route
open Line.ZTransform (load)
variable {s : ℕ → ℕ} {A : ℕ → Array VecZ}

theorem measureColumn : Measured (Arena.column A) := Measured.via vectorMeasure _

theorem spaceColumn (he : ∀ N, (A N).size = s N) (hs : ∀ N, 2^32 ≤ N → s N ≤ C*N) :
    Tapes.LinearSpace (Arena.column A) := by
  refine ⟨3*C+1,fun N hn ↦ ?_⟩
  change (Codec.vecList.pack (A N)).length ≤ _
  rw [Strand.vectorWords,he,Nat.add_mul,Nat.mul_assoc]
  have := hs N hn
  omega

theorem issue (hs : Num W.env (fun x ↦ s (W.N x))) (he : ∀ N, (A N).size = s N)
    (bound : ∀ N, 2^32 ≤ N → s N ≤ C*N)
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y < s (U.N y)) → V U.env (fun y ↦ load (A (U.N y)) (i y))) :
    Issued.Total W (Arena.column A) := by
  refine Issued.total (Canopy.Column.write (A:=fun x ↦ A (W.N x)) hs (fun _ ↦ he _) ?_)
    (4*C+1) ?_
  · intro β U q i v hi hl
    have hu := step v hi (fun y ↦ by rw [v.size];exact hl y)
    rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at hu
    exact hu
  · intro x hn
    have hh := Nat.le_mul_of_pos_right (W.N x) (precisionPos (W.N x))
    refine le_trans ?_ (Nat.mul_le_mul_left _ hh)
    rw [Nat.add_mul,Nat.mul_assoc]
    have := bound _ hn
    omega

end Route
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
