import FastPrepLengthsFixed

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 95000

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


variable {d : α → ℕ} {u' v' : α → Digits.Code} {z : α → ℂ}
open Line.ZTransform


open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits
  regDigitsAt fieldDigitsAt


variable {w p : Bool}

theorem sharedProgram (hr : X.HasRoot) (hn : ∀ x, X.Sound x → divisionSpace (X.N x) ≤ n x)
    (loc : X.Located n (fun _ ↦ vectorWords+23))
    (h : Num (env (X.before n)) (fun x ↦ turnBound (X.N x))) :
    X.Supplies n Codec.commonFields X.N (fun x ↦ precision (X.N x)) := by
  have ht := Scale.coeffUnit (X.beforeInput n)
  have hc : Shift (env (X.before n)) (fun x ↦ coeffBits (X.N x)) := scalar ht.val
  have hs := ((hc.add (Shift.const 7)).add (Shift.const 1)).add (extraShift h)
  apply suppliedCommon hr hn
  · exact ⟨loc.low,fun x hx ↦ by rw [sharedWidth]; exact loc.high _ hx,loc.start⟩
  · exact hs.val.eq (by intro; simp only [turnDigits])

theorem modeProgram (loc : X.Located n (fun _ ↦ 3*vectorWords+23))
    (ht : Num (env (X.before n)) (fun x ↦ turnBound (X.N x)))
    (hr : Num (env (X.before n)) (fun x ↦ regBoundAt (X.N x) w))
    (hf : Num (env (X.before n)) (fun x ↦ fldBoundAt (X.N x) w p)) :
    X.Supplies n (Codec.varying w p) X.N (fun x ↦ precision (X.N x)) := by
  apply suppliedMode
  · exact ⟨loc.low,fun x hx ↦ by rw [modeWidth]; exact loc.high _ hx,loc.start⟩
  · exact ⟨scalar (Scale.coeffUnit (X.beforeInput n)).val,extraShift ht,extraShift hr,
      extraShift hf⟩

end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
