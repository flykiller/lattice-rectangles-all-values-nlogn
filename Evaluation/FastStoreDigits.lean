import FastStoreHeader
import FastReadyUniform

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

theorem digits (w p : Bool) :
    Linear rotationDigits ∧ Linear (fun N ↦ regDigitsAt N w) ∧
    Linear (fun N ↦ fieldDigitsAt N w p) := by
  obtain ⟨K,h⟩ := actualDigits
  exact ⟨⟨K,fun N hn ↦ (h N hn w p).1⟩,⟨K,fun N hn ↦ (h N hn w p).2.1⟩,
    ⟨K,fun N hn ↦ (h N hn w p).2.2⟩⟩

theorem shifts (w p : Bool) : Record (shiftFields w p) := by
  obtain ⟨a,b,c⟩ := digits w p
  have t : Linear (fun N ↦ extra (turnBound N)) :=
    a.le (fun N _ ↦ by rw [turnDigits]; exact Nat.le_add_left _ _)
  have r : Linear (fun N ↦ extra (regBoundAt N w)) :=
    b.le (fun N _ ↦ by
      simp only [regDigitsAt,regDigits]
      exact Nat.le_add_left _ _)
  have f : Linear (fun N ↦ extra (fldBoundAt N w p)) :=
    c.le (fun N _ ↦ by
      simp only [fieldDigitsAt,fldDigits]
      exact Nat.le_add_left _ _)
  exact (Linear.coeff.unit.both t.unit).both (r.unit.both f.unit)

theorem rowScale : Linear Words.rowBits := by
  refine ⟨WidthProof.factor,fun N hn ↦ ?_⟩
  have h := (WidthProof.sizes hn).row
  unfold Words.rowSigned at h
  omega

theorem scaleFields :
    Linear (Catalogue.leafWidth matrixBits orders) ∧
    Linear (Catalogue.width orders Build.Q) ∧ Linear (Catalogue.sampleWidth orders) := by
  have h := fun N (hn : 2^32 ≤ N) ↦ fixedPrecision hn matrixBits orders Build.Q
  exact ⟨⟨_,fun N hn ↦ (h N hn).2.2.2.2.2.2.1⟩,⟨_,fun N hn ↦ (h N hn).2.2.2.2.2.2.2⟩,
    ⟨_,fun N hn ↦ (h N hn).2.2.2.2.1⟩⟩

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
