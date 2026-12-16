import FastCalcInterval
import FastReadyQuery

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

open Level RegularCount
open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples Regular.build Fields.build RadialNode.prepare queryTree queryRows
  rotationDigits Interp.prepare Radial.points

variable {N s l r : α → ℕ} {w p : Bool}

noncomputable def samples (N s l r : ℕ) (w p : Bool) :=
  (sampleInterval N s Build.Q orders p (queryTree w p N) (queryRows N) l r).data

noncomputable def regTable (N : ℕ) (w : Bool) :=
  Regular.build orders N (regularDigits orders N w (queryRows N))
    (Catalogue.sampleWidth orders N) (nodeSamples orders N w)

noncomputable def fldTable (N : ℕ) (w p : Bool) :=
  Fields.build orders N (fieldDigits orders Build.Q N w (queryTree w p N))
    (Catalogue.sampleWidth orders N) (nodeSamples orders N w)

def TablesReady (E : α → ι → ℤ) (N s : α → ℕ) (w p : Bool) :=
  FinishInputs E Build.Q N s (fun x ↦ rotationDigits (N x))
    (fun x ↦ Words.rowBits (N x)) (fun x ↦ coeffBits (N x)+7)
    (fun x ↦ coeffBits (N x)+2) (fun x ↦ Catalogue.leafWidth matrixBits orders (N x))
    (fun x ↦ Catalogue.width orders Build.Q (N x))
    (fun x ↦ Interp.prepare orders (N x) (rotationDigits (N x)))
    (fun x ↦ Radial.points (N x)) (fun x ↦ regTable (N x) w) (fun x ↦ fldTable (N x) w p)

structure Loaded (E : α → ι → ℤ) (N s l r : α → ℕ) (w p : Bool) : Prop where
  tables : TablesReady E N s w p
  start : Num E l
  stop : Num E r
  high : Endpoint E id Build.Q N s (fun x ↦ Radial.points (N x))
    (fun x ↦ (samples (N x) (s x) (l x) (r x) w p).1)
  low : Endpoint E id Build.Q N s (fun x ↦ Radial.points (N x))
    (fun x ↦ (samples (N x) (s x) (l x) (r x) w p).2)

theorem Loaded.direct (d : Loaded E N s l r w p) :
    F E (fun x ↦ Direct.query (RadialNode.prepare (N x)) (s x) (l x) (r x) w p) := by
  apply (interval (src := fun x ↦ samples (N x) (s x) (l x) (r x) w p)
    d.tables d.start d.stop d.high d.low w p).eq
  intro x
  rw [actualFinish]
  rfl

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
