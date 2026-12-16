import FastRegCore

namespace Rectangles.Analysis.Digits.Fast.Regular

-- Compute the error multiplier before touching any approximations.
def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => total f j + f j

end Rectangles.Analysis.Digits.Fast.Regular
