import FastCalcAdjust

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

open RegularCount Level
open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Transfer.line
  Regular.build Fields.build RadialNode.prepare RadialNode.nodes
  nodeSamples rotationDigits queryTree queryRows

variable {N s : α → ℕ} {w p : Bool}

def sizeAt (N : ℕ) := Center.size N (denominator N)

structure Centers (E : α → ι → ℤ) (N b : α → ℕ) : Prop where
  guards : Guards E (fun x ↦ sizeAt (N x))
  pi : V E (fun x ↦ Series.piCode.eval (Center.piBits (sizeAt (N x)) (b x)))

theorem Centers.make {b : α → ℕ} (d : Centers E N b) (g : Grid E N s) (h : Shift E b) :
    Scales E (fun x ↦ Center.prepare (N x) (denominator (N x)) (b x)) :=
  centerScales g.center h d.guards d.pi

structure Bases (E : α → ι → ℤ) (N b : α → ℕ) : Prop where
  roots : Roots E (fun x ↦ Interp.roots orders (b x))
  pi : V E (fun x ↦ Series.piCode.eval (commonBits (b x)))

structure Seeds (E : α → ι → ℤ) (N : α → ℕ) (w p : Bool) : Prop where
  adjusted : Adjusted E N w p
  rowUnit : Shift E (fun x ↦ Words.rowBits (N x))
  leafUnit : Shift E (fun x ↦ Catalogue.leafWidth matrixBits orders (N x))
  boxUnit : Shift E (fun x ↦ Catalogue.width orders Build.Q (N x))
  sampleUnit : Shift E (fun x ↦ Catalogue.sampleWidth orders (N x))
  scalar : PointScale E N (fun x ↦ Single.bits (N x).sqrt (coeffBits (N x)+7))
  nodes : Nodes E N w
  reg : Bases E N (fun x ↦ regDigitsAt (N x) w)
  field : Bases E N (fun x ↦ fieldDigitsAt (N x) w p)
  fieldCenter : Centers E N (fun x ↦ fieldDigitsAt (N x) w p)
  rotation : Roots E (fun x ↦ Interp.roots orders (rotationDigits (N x)))
  rotationCenter : Centers E N (fun x ↦ rotationDigits (N x))

theorem Seeds.tables (d : Seeds E N w p) (g : Grid E N s) : TablesReady E N s w p := by
  obtain ⟨a,r,y⟩ := d.adjusted.units
  have reg := Calc.build (v := fun x ↦ nodeSamples orders (N x) w) g
    r.val d.sampleUnit.val d.nodes d.reg.roots (g.common r d.reg.pi)
  have field := Calc.fieldBank (v := fun x ↦ nodeSamples orders (N x) w) g
    y.val d.sampleUnit.val d.nodes d.field.roots (g.common y d.field.pi) (d.fieldCenter.make g y)
  exact ⟨⟨g,a,d.rowUnit,d.adjusted.unit.add (Shift.const 7),d.scalar,
    ⟨d.rotation,d.rotationCenter.make g a⟩,reg⟩,d.adjusted.unit.add (Shift.const 2),
    d.leafUnit,d.boxUnit,field⟩

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
