import FastCellCorners

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w a c m N x : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.Corner
open Line Line.Fixed Level
variable {C : ChartZ}

noncomputable def selected (N x : ℕ) (C : ChartZ) :=
  OrderRead.pageHeader N (Axes.oriented N x C)

noncomputable def chosen (N x : ℕ) (C : ChartZ) :=
  (Level.openBox N (Direction.store N Direction.table) (Axes.oriented N x C)
    (selected N x C) (Rounded.key N x C)).data.2

theorem selectedSmall (hn : 2^32 ≤ N) (x : ℕ) (C : ChartZ) :
    let k := (selected N x C).address
    k.first ≤ 2^precision N ∧ k.stop ≤ 2^precision N ∧ Small N (chosen N x C) := by
  obtain ⟨hl,hr⟩ := address hn (Axes.oriented N x C)
  exact ⟨hl,hr,opened hn _ _ _ _⟩

theorem positions (g : Size N w a c) (hs : Ready m N s M)
    (h120 : M 120 = (left (chosen N x C) (selected N x C).address : Word w))
    (h121 : M 121 = (right (chosen N x C) (selected N x C).address : Word w))
    (hc : Positions.base ≤ c) :
    Positions.run.Works a c m N s M (fun T ↦
      Positions.Correct T (left (chosen N x C) (selected N x C).address)
        (right (chosen N x C) (selected N x C).address) ∧
      Stable M T 122 (Batch.depth Positions.terms)) := by
  have hv := (selectedSmall g.large x C).2.2
  refine (Positions.machine g hs (hv.ranks _) (hv.ranks _) h120 h121 hc).weaken ?_
  exact fun _ ht ↦ ⟨Positions.read g.positiveWidth ht.1,ht.2⟩

theorem fromBlock (g : Size N w a c) (hs : Ready m N s M)
    (hc : Batch.results M 88 (Axes.chartFields C))
    (hf : Batch.results M 96 (Axes.values N x C))
    (hp : Positions.Correct M (left (chosen N x C) (selected N x C).address)
      (right (chosen N x C) (selected N x C).address))
    (hi : Batch.results M 127 (valuesAt M (chosen N x C)))
    (hb : Axes.Bounds N x C) (hd : base ≤ c) :
    run.Works a c m N s M (fun T ↦
      tips T = (Level.corners (Axes.oriented N x C) (selected N x C).address
        (chosen N x C)).data ∧ Stable M T 133 (Batch.depth terms)) :=
  machine g hs hc hf hp hi hb (selectedSmall g.large x C).2.2 hd

end Cells.Corner
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
