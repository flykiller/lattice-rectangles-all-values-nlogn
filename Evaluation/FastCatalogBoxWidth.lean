import FastCatalogBank

namespace Rectangles.Analysis.Digits.Fast
open Line Line.Fixed Finset
open Nodal (orders)
open Series (asC Fraction)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

namespace Catalogue

theorem gainEq : gain orders Build.Q = Words.boxGain := by
  have he (e : Fin 2) : Nat.clog 2 (weight orders Build.Q e) = Words.factorGain e := by
    rw [Words.factorGain, ← weightEq, Nat.ceil_natCast]
  rw [gain,he,he,Words.boxGain]
  apply le_antisymm
  · exact max_le (Finset.le_sup (f:=Words.factorGain) (mem_univ _))
      (Finset.le_sup (f:=Words.factorGain) (mem_univ _))
  · apply Finset.sup_le
    intro e _
    fin_cases e
    · exact le_max_left _ _
    · exact le_max_right _ _

theorem widthEq (N : ℕ) : width orders Build.Q N = Words.boxBits N := by
  unfold width
  rw [gainEq]
  rfl

end Catalogue

end Rectangles.Analysis.Digits.Fast
