import FastCanopyWindows
import FastReadRecovered

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Canopy
open Ledger Ledger.Strand Safe
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Lookup
open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Transfer.line
  LeafBank.material RadialNode.nodes Radial.points RegData.sample queryRows queryTree
  RadialNode.prepare Calc.samples Calc.answer
variable {S J A B : α → ℕ}

variable (h : Tapes.Present W Assembly.whole)
include h

theorem image : Directory.layout.view W W.N :=
  Packed.view (Tapes.Present.split h).2

theorem common : Directory.common.view W W.N := (image h).1

theorem mode (w p : Bool) : (Directory.byMode w p).view W W.N :=
  Codec.mode (d:=Directory.byMode w)
    (Codec.mode (d:=fun b ↦ Codec.modes (Directory.byMode b)) (image h).2 w) p

theorem sizes (hs : Num W.env S) : Codec.Sizes W W.N S :=
  Codec.headerSizes (common h).1.1 hs

theorem seeds (w p : Bool) : Calc.Seeds W.env W.N w p :=
  Codec.seeds (common h).1.2 (mode h w p).1

theorem points : Codec.points.view W (fun x ↦ Radial.points (W.N x)) := (common h).2.1

theorem rows : Codec.rowTables.view W (fun x ↦ queryRows (W.N x)) := (common h).2.2

theorem tree (w p : Bool) : Codec.LevelView W (fun x ↦ queryTree w p (W.N x)) :=
  Codec.unpack (mode h w p).2

end Lookup
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
