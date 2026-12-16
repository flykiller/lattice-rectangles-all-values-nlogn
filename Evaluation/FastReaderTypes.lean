import FastSliceCore

namespace Rectangles.Analysis.Line
namespace Build
abbrev Plane (α : Type) := Array (Array α)
abbrev Family (α : Type) := Plane (Plane α)

abbrev Key := VecZ × VecZ
abbrev Shape := ℕ × ℕ

end Build
namespace Fixed
abbrev Cache := Array (Array (Array Leaf))

end Fixed
end Rectangles.Analysis.Line
