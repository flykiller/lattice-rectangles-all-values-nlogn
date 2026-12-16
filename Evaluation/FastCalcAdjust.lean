import FastCalcCenter
import FastCalcLoaded

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

open RegularCount
open Nodal (orders)
open Online
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Transfer.line
  Regular.build Fields.build queryTree queryRows RadialNode.prepare RadialNode.nodes
  nodeSamples Interp.prepare

variable {N s : α → ℕ} {w p : Bool}

noncomputable def sampleMass (N : ℕ) (w : Bool) := Interp.mass orders (nodeSamples orders N w)
noncomputable def turnBound (N : ℕ) := rotateCap orders id N (queryRows N)
noncomputable def regBoundAt (N : ℕ) (w : Bool) :=
  regularCap orders N (sampleMass N w) (queryRows N)
noncomputable def fldBoundAt (N : ℕ) (w p : Bool) :=
  let v := endpointCap orders Build.Q N (sampleMass N w) (queryTree w p N) w
  v+v

theorem turnDigits (N : ℕ) : rotationDigits N = coeffBits N+7+1+extra (turnBound N) := by
  simp only [rotationDigits,InterpWidth.digits,turnBound,queryRows]
theorem regDigits (N : ℕ) (w : Bool) :
    regularDigits orders N w (queryRows N) = coeffBits N+7+extra (regBoundAt N w) := by
  simp only [regularDigits,regBoundAt,sampleMass]
theorem fldDigits (N : ℕ) (w p : Bool) :
    fieldDigits orders Build.Q N w (queryTree w p N) = coeffBits N+7+extra (fldBoundAt N w p) := by
  simp only [fieldDigits,fldBoundAt,sampleMass]

def Nodes (E : α → ι → ℤ) (N : α → ℕ) (w : Bool) :=
  ∀ i, V E (fun x ↦ nodeSamples orders (N x) w i)

structure Measured (E : α → ι → ℤ) (N s : α → ℕ) (w p : Bool) : Prop where
  grid : Grid E N s
  rows : RowCaps (k := orders) E id (fun x ↦ queryRows (N x))
  tree : PlanCaps E (fun x ↦ queryTree w p (N x))
  data : Nodes E N w

theorem Measured.programs (t : Measured E N s w p) :
    ComputesExtra E (fun x ↦ turnBound (N x)) ∧
    ComputesExtra E (fun x ↦ regBoundAt (N x) w) ∧
    ComputesExtra E (fun x ↦ fldBoundAt (N x) w p) :=
  precisions t.grid t.rows t.tree (V.mass (u := fun x ↦ nodeSamples orders (N x) w) t.data)
    Build.Q w

structure Adjusted (E : α → ι → ℤ) (N : α → ℕ) (w p : Bool) : Prop where
  unit : Shift E (fun x ↦ coeffBits (N x))
  rotation : Shift E (fun x ↦ extra (turnBound (N x)))
  regular : Shift E (fun x ↦ extra (regBoundAt (N x) w))
  fields : Shift E (fun x ↦ extra (fldBoundAt (N x) w p))

noncomputable def regDigitsAt (N : ℕ) (w : Bool) := regularDigits orders N w (queryRows N)
noncomputable def fieldDigitsAt (N : ℕ) (w p : Bool) :=
  fieldDigits orders Build.Q N w (queryTree w p N)

theorem Adjusted.units (h : Adjusted E N w p) :
    Shift E (fun x ↦ rotationDigits (N x)) ∧ Shift E (fun x ↦ regDigitsAt (N x) w) ∧
    Shift E (fun x ↦ fieldDigitsAt (N x) w p) := by
  have t := h.unit.add (Shift.const 7)
  simp only [regDigitsAt,fieldDigitsAt,turnDigits,regDigits,fldDigits]
  exact ⟨(t.add (Shift.const 1)).add h.rotation,t.add h.regular,t.add h.fields⟩

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
