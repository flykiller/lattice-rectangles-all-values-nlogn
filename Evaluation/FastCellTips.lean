import FastCellRequest

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w a c m N x u l i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.RequestRead
open Line Line.Fixed Level
variable {cell : Bool} {S : Finset ℕ}

def fromTips (cell : Bool) := (RowRead.run cell).seq run
def budget (cell : Bool) := max (RowRead.base cell) base

def saved (N x u l i j k : ℕ) (cell : Bool) (M T : Mem w) :=
  let r := RowRead.row N x u l i j k cell
  Batch.results T 68 (RowRead.values r) ∧
  Address.result T = Series.request N x (denominator N) r ∧
    Stable M T 68 (max (Batch.depth (RowRead.terms cell)) (73-68+depth))

theorem prepare (g : Size N w a c) (h : Ready m N s M)
    (hp : Parameters N x M) (hi : Inputs RowRead.addr (RowRead.inputs N x u l i j k) 68 M)
    (hu : 0 < u) (hb : u ≤ 2*N.sqrt)
    (ht : captures S l (.many i j k)) (hs : ∀ a ∈ S, a ≤ N.sqrt)
    (hx : x < grid N) (hc : budget cell ≤ c) :
    (fromTips cell).Works a c m N s M (saved N x u l i j k cell M) := by
  obtain ⟨hc1,hc2⟩ := max_le_iff.mp hc
  have hr := RowRead.captured g.large hx hu hb ht hs
  obtain ⟨hj,hd⟩ := RowRead.good hr ht hs cell
  refine (RowRead.machine g h hi hr hc1).seq ?_
  intro t T hT h'
  obtain ⟨he,hf⟩ := h'
  refine (machine g hT (hp.keep hf (by decide)) he ⟨g.large,hx,hj,hd⟩ hc2).weaken ?_
  intro U hU
  obtain ⟨hz,hv⟩ := hU
  exact ⟨hv.results he (by decide) (by simp [RowRead.values]),hz,hf.join hv (by decide)⟩

theorem service (hc : budget cell ≤ c) :
    ∃ B, ∀ a ≥ B, divideWidth c ≤ a ∧
    ∀ N, 2^32 ≤ N → ∀ m x u l i j k (S : Finset ℕ)
      (s : Bank (a*precision N)) (M : Mem (a*precision N)),
      Ready m N s M → Parameters N x M →
      Inputs RowRead.addr (RowRead.inputs N x u l i j k) 68 M →
      0 < u → u ≤ 2*N.sqrt → captures S l (.many i j k) → (∀ v ∈ S, v ≤ N.sqrt) →
      x < grid N → (fromTips cell).Finished a c m N s M (saved N x u l i j k cell M) := by
  have hp : 0 < c := lt_of_lt_of_le (by unfold budget RowRead.base; positivity) hc
  obtain ⟨B,hb⟩ := (fromTips cell).finish hp
  refine ⟨B,?_⟩
  intro a ha
  obtain ⟨hd,hb'⟩ := hb a ha
  refine ⟨hd,?_⟩
  intro N hn m x u l i j k S s M h hq hi hu hv ht hs hx
  exact hb' N hn m s M _ h (prepare ⟨hn,hp,hd,rfl⟩ h hq hi hu hv ht hs hx hc)

end Cells.RequestRead
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
