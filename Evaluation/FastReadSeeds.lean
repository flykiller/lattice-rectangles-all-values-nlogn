import FastReadParams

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

namespace Codec
open Calc RegularCount
open Nodal (orders)
variable {N : α → ℕ} {w p : Bool} {b : ℕ → ℕ}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits
  regDigitsAt fieldDigitsAt

noncomputable def rootsAt (b : ℕ → ℕ) :=
  column.via (fun n (i : Fin orders) ↦ (Interp.roots orders (b n))[i.val]'i.isLt)

def piAt (b : ℕ → ℕ) := vec.via (fun n ↦ Series.piCode.eval (b n))

noncomputable def basisAt (b : ℕ → ℕ) := (rootsAt b).both (piAt (fun n ↦ commonBits (b n)))

def centerAt (b : ℕ → ℕ) : Codec ℕ :=
  ((unitAt (fun n ↦ extra (sizeAt n + sizeAt n + 1))).both
    (unitAt (fun n ↦ extra (sizeAt n+1+1)))).both
      (piAt (fun n ↦ Center.piBits (sizeAt n) (b n)))

theorem basis (t : (basisAt b).view W N) : Bases W.env N (fun x ↦ b (N x)) :=
  ⟨t.1,t.2⟩

theorem center (t : (centerAt b).view W N) : Centers W.env N (fun x ↦ b (N x)) :=
  ⟨⟨t.1.1,t.1.2⟩,t.2⟩

noncomputable def commonFields : Codec ℕ :=
  (((unitAt Words.rowBits).both (unitAt (Catalogue.leafWidth matrixBits orders))).both
    ((unitAt (Catalogue.width orders Build.Q)).both (unitAt (Catalogue.sampleWidth orders)))).both
    (pointFields.both ((rootsAt rotationDigits).both (centerAt rotationDigits)))

noncomputable def varying (w p : Bool) : Codec ℕ :=
  (((shiftFields w p).both (column.via (fun n ↦ nodeSamples orders n w))).both
    (basisAt (fun n ↦ regDigitsAt n w))).both
    ((basisAt (fun n ↦ fieldDigitsAt n w p)).both (centerAt (fun n ↦ fieldDigitsAt n w p)))

theorem seeds (t : commonFields.view W N) (v : (varying w p).view W N) :
    Calc.Seeds W.env N w p :=
  ⟨shifts v.1.1.1,t.1.1.1,t.1.1.2,t.1.2.1,t.1.2.2,pointScale t.2.1,node v.1.1.2,
    basis v.1.2,basis v.2.1,center v.2.2,t.2.2.1,center t.2.2.2⟩

end Codec
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
