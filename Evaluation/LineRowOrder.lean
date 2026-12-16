import FarCell
import OrderBudget
import LatticeVec

noncomputable section
namespace Rectangles.Analysis.Line
open Far Finset
def rowMass (j : ℕ) := ∑ i : Fin 94, ‖(Lagrange.basis univ Wide.fixed i).coeff j‖
def matrixMass := ∑ j ∈ range 94, rowMass j
def matrixBits := Nat.clog 2 (⌈matrixMass⌉₊+1)

namespace Nodal
-- The condition number is a constant of the outer interpolation grid.
abbrev steps := stepsFor matrixBits
abbrev orders := steps + 1

end Nodal
namespace Words
abbrev Vector := Fin Nodal.orders → VecZ

end Words
end Rectangles.Analysis.Line
