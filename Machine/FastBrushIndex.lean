import FastBrushChunk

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

def position (N : ℕ) (u : Source) :=
  index N u.1 (if hd : 0 < u.1 then Machine.Mixed.index (Machine.Mixed.tables hd) u.2 else 0)

theorem member (hn : 2 ≤ N) (_hi : live N i) : source N i ∈ Spread.sources N :=
  mem_sigma.mpr ⟨valid hn _,Poles.memUnits (Nat.succ_pos _) _⟩

theorem inverse (hi : live N i) : position N (source N i) = i := by
  have hd : 0 < degree N i := Nat.succ_pos _
  have ht := Machine.Mixed.tablesCorrect hd
  have he := (ht.forth (rank N i) (by rw [ht.backwardSize]; exact hi)).2
  simp only [source,position,Columns.unitAt,dite_eq_left hd,he,undo]

theorem forward {z : Source} (hz : z ∈ Spread.sources N) :
    position N z < total N ∧ live N (position N z) ∧ source N (position N z) = z := by
  obtain ⟨d,v⟩ := z
  have hd : d ∈ Ico 1 (4*N.sqrt) := (mem_sigma.mp hz).1
  have hp : 0 < d := (mem_Ico.mp hd).1
  obtain ⟨hr,hu⟩ := Columns.position hp v
  simp only [position,dite_eq_left hp]
  refine ⟨inside hd hr,?_,?_⟩
  · rw [live,(coords hd _).1,(coords hd _).2]
    exact hr
  · rw [source,(coords hd _).2,(coords hd _).1,hu]

theorem reindex {δ : Type} [AddCommMonoid δ] (hn : 2 ≤ N) (f : Source → δ) :
    (∑ i ∈ range (total N), if live N i then f (source N i) else 0) =
      ∑ z ∈ Spread.sources N, f z := by
  rw [← sum_filter]
  refine sum_bij (fun i _ ↦ source N i) (fun _ hi ↦ member hn (mem_filter.mp hi).2) ?_ ?_
    (fun _ _ ↦ rfl)
  · intro i hi j hj he
    have hu := inverse (mem_filter.mp hi).2
    rw [he,inverse (mem_filter.mp hj).2] at hu
    exact hu.symm
  · intro z hz
    obtain ⟨hl,ha,he⟩ := forward hz
    exact ⟨_,mem_filter.mpr ⟨mem_range.mpr hl,ha⟩,he⟩

end Chunk
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
