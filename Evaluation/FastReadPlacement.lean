import FastReadInputs

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.World
open Line
variable {α β : Type} {W : World α} {x : α}
variable {f g : α → ℤ} {n p : α → ℕ}

namespace Directory
open Calc RegularCount
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits
  regDigitsAt fieldDigitsAt Radial.points

/-- All four modes start from the same directory and four call arguments.
    Constructing the static part of the memory is a separate setup obligation. -/
theorem placement (D : ℕ) :
    let W := context D
    Codec.Sizes W Args.N Args.s ∧ Num W.env Args.l ∧ Num W.env Args.r ∧
    Codec.points.view W (fun x ↦ Radial.points x.N) ∧
    Codec.rowTables.view W (fun x ↦ queryRows x.N) ∧
    ∀ w p, Calc.Seeds W.env Args.N w p ∧ Codec.LevelView W (fun x ↦ queryTree w p x.N) :=
  ⟨sizes D,leftArg D,rightArg D,points D,rows D,fun w p ↦ ⟨seeds D w p,tree D w p⟩⟩

end Directory
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
