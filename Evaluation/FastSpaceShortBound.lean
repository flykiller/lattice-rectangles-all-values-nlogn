import FastSpaceShortFraction

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k B C D K L R : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Service
open Line Line.Fixed RegularCount Tensor World World.Directory Setup Setup.SeriesWork
attribute [local irreducible] Directory.words Relocate.limit

namespace ShortRange
variable {u v : Code} {t : Bank w}

noncomputable def both (f : Bool → ℕ) := max (f false) (f true)

theorem each (f : Bool → ℕ) (b : Bool) : f b ≤ both f := by
  cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

noncomputable def worst (L : ℕ) :=
  (Finset.range L).sup fun N ↦ (Finset.range (grid N)).sup fun s ↦
    (Finset.range (N.sqrt+2)).sup fun l ↦ (Finset.range (N.sqrt+1)).sup fun r ↦
      both fun v ↦ both fun p ↦ ⌈error N s l r v p⌉₊

theorem atMost {s l r : ℕ} (h : N < L) (hs : s < grid N) (hl : l ≤ N.sqrt+1)
    (hr : r ≤ N.sqrt) (v p : Bool) : error N s l r v p ≤ (worst L : ℝ) := by
  apply (Nat.le_ceil _).trans
  apply Nat.cast_le.mpr
  unfold worst
  refine le_trans ?_ (Finset.le_sup (f := _) (Finset.mem_range.mpr h))
  refine le_trans ?_ (Finset.le_sup (f := _) (Finset.mem_range.mpr hs))
  refine le_trans ?_ (Finset.le_sup (f := _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)))
  refine le_trans ?_ (Finset.le_sup (f := _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))
  exact (each (fun t ↦ ⌈error N s l r v t⌉₊) p).trans
    (each (fun v ↦ both fun p ↦ ⌈error N s l r v p⌉₊) v)

theorem all {st : State w} (hw : 0 < w) (h : st.mem = blank w) {s l r : ℕ}
    (hn : N < L) (hs : s < grid N) (hl : l ≤ N.sqrt+1)
    (hr : r ≤ N.sqrt) (hc : worst L ≤ C) :
    T06.accurate C N s l r st :=
  accurateUp (accurate hw h (atMost hn hs hl hr)) hc

end ShortRange
end Cells.Service

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
