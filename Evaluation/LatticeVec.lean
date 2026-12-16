import Mathlib.Data.Int.Basic

namespace Rectangles.Analysis.Line
abbrev VecZ := ℤ × ℤ

namespace Fixed
def times (a b : VecZ) : VecZ :=
  (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)

end Fixed
end Rectangles.Analysis.Line
