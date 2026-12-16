import FastRecovery
import TreeSamples

namespace Rectangles.Analysis.Line
open Safe
def coeffBits (N : ℕ) := workBits N + (3*precision N+12)

def leafM (N : ℕ) := (balanced N).leaf

variable {N : ℕ}
theorem coeffLinear (hn : 2 ≤ N) : coeffBits N ≤ 8*precision N+72 := by
  unfold coeffBits; have := bitsLinear hn; omega

end Rectangles.Analysis.Line
