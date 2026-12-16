import FastStorePages
import FastReadDirectory

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N i j k : ℕ} 

namespace Cells.World
open Line Line.Fixed RegularCount Tensor
variable {α β γ : Type} {d : Codec α} {e : Codec β} {v : α} {u : β}
variable {L R B C : ℕ}

namespace BSize
open Codec Cells.Calc
open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits
  regDigitsAt fieldDigitsAt
attribute [local irreducible] Directory.common Directory.byMode Directory.layout

theorem tree (w p : Bool) : Family Codec.tree (queryTree w p) :=
  ((boxes w p).pair (indices w p)).pair ((layers w p).pair (tails w p))

theorem common : Record Directory.common := by
  rw [Directory.common]
  exact (header.both shared).both (points.both rows)

theorem mode (w p : Bool) : Record (Directory.byMode w p) := by
  rw [Directory.byMode]
  exact (perMode w p).both (record (tree w p))

theorem layout : Record Directory.layout := by
  rw [Directory.layout]
  exact common.both (Record.modes (fun w ↦ Record.modes (mode w)))

end BSize

namespace Directory
open Calc
attribute [local irreducible] common byMode layout

theorem bounded : ∃ D, ∀ N, 2^32 ≤ N → Bounded D N := by
  obtain ⟨D,h⟩ := BSize.Family.uniform BSize.layout
  exact ⟨D,fun N hn ↦ (h N hn).width⟩

end Directory
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
