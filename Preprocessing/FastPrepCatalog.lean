import FastPrepCoeff

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

namespace Scale
variable {W : World α}


open World
open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits
  regDigitsAt fieldDigitsAt Catalogue.gain


theorem scale (h : Num W.env W.N) :
    Num W.env (fun x ↦ Catalogue.scale (W.N x)) :=
  ((precisionAt h).add (Num.const 9)).div (Num.const 10)

theorem sample (h : Num W.env W.N) (i : ℕ) :
    Num W.env (fun x ↦ Catalogue.sampleWidth i (W.N x)) :=
  ceilLog ((((Num.const 2).mul (radius h)).pow i).mul (Num.const i))

theorem leaf (h : Num W.env W.N) (r : Num W.env (fun x ↦ (W.N x).sqrt)) (i j : ℕ) :
    Num W.env (fun x ↦ Catalogue.leafWidth i j (W.N x)) := by
  have t := (((coeff h).add (precisionAt h)).add (Num.const i)).add (Num.const 2)
  have f := (t.add (ceilLog (width r 2))).add (Num.const (Nat.clog 2 j))
  exact (f.add (Num.const 3)).add (Num.const 1)

theorem box (h : Num W.env W.N) (i j : ℕ) :
    Num W.env (fun x ↦ Catalogue.width i j (W.N x)) := by
  have z := (Num.const 64).add ((Num.const 5).mul (precisionAt h))
  have p := (((Num.const 2).mul z).add (Num.const 2)).mul (Num.const (j+i+2))
  have l := ((Num.const 1).add (scale h)).mul (Num.const i)
  have s := ((l.add (Num.const (Catalogue.gain i j))).add p).add (Num.const 1)
  exact ((z.add s).add p).add p

theorem row (h : Num W.env W.N) :
    Num W.env (fun x ↦ Words.rowBits (W.N x)) := by
  have t := (((Num.const 1).add (scale h)).mul (Num.const orders)).add
    (Num.const (Nat.clog 2 (2*orders)))
  have l := (precisionAt h).add (Num.const 3)
  have z := ((t.add (l.mul (Num.const 2))).add (Num.const 1)).add (precisionAt h)
  exact z.eq (fun x ↦ Catalogue.rowWidthEq (W.N x))

theorem scalars (h : Num W.env W.N) (r : Num W.env (fun x ↦ (W.N x).sqrt)) :
    Shift W.env (fun x ↦ Words.rowBits (W.N x)) ∧
    Shift W.env (fun x ↦ Catalogue.leafWidth matrixBits orders (W.N x)) ∧
    Shift W.env (fun x ↦ Catalogue.width orders Build.Q (W.N x)) ∧
    Shift W.env (fun x ↦ Catalogue.sampleWidth orders (W.N x)) := by
  obtain ⟨hl,hb,hs⟩ := BSize.scaleFields
  exact ⟨unitOfLinear (row h) BSize.rowScale,unitOfLinear (leaf h r _ _) hl,
    unitOfLinear (box h _ _) hb,unitOfLinear (sample h _) hs⟩

end Scale
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
