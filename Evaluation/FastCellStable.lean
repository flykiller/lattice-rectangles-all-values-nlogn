import FastCellFragment

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w a c N i j k d e : ℕ} {M : Mem w}

namespace Cells
open Line
variable {T U : Mem w} {vs : List ℤ}

theorem Stable.before (h : Stable M T k d) (hi : 9 ≤ i) (hj : i < k) : T i = M i :=
  h i hi (Or.inl hj)

theorem Stable.join (h : Stable M T k d) (h' : Stable T U j e) (hj : k ≤ j) :
    Stable M U k (max d (j-k+e)) := by
  intro i hi hx
  rw [h' i hi (by omega),h i hi (by omega)]

theorem Stable.results (h : Stable M T k d) (hv : Batch.results M i vs)
    (hi : 9 ≤ i) (hk : i+vs.length ≤ k) : Batch.results T i vs := by
  induction vs generalizing i with
  | nil => exact True.intro
  | cons v vs ih =>
    rw [List.length_cons] at hk
    refine ⟨?_,ih hv.2 (by omega) (by omega)⟩
    rw [h.before hi (by omega)]
    exact hv.1

theorem Size.positiveWidth (g : Size N w a c) : 0 < w :=
  Nat.zero_lt_of_lt g.digits.1

end Cells
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
