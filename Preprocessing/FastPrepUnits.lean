import FastPrepCatalog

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


noncomputable def scaleFields : Codec ℕ :=
  ((Codec.unitAt Words.rowBits).both (Codec.unitAt (Catalogue.leafWidth matrixBits orders))).both
    ((Codec.unitAt (Catalogue.width orders Build.Q)).both (Codec.unitAt (Catalogue.sampleWidth orders)))

theorem scales (h : Num W.env W.N) (r : Num W.env (fun x ↦ (W.N x).sqrt)) :
    Frame.Fields W (fun x ↦ scaleFields.pack (W.N x)) := by
  obtain ⟨a,b,c,d⟩ := scalars h r
  exact ((Frame.Fields.single a.val).join (Frame.Fields.single b.val)).join
    ((Frame.Fields.single c.val).join (Frame.Fields.single d.val))

theorem pointBits (h : Num W.env W.N) (r : Num W.env (fun x ↦ (W.N x).sqrt)) :
    Num W.env (fun x ↦ Single.bits (W.N x).sqrt (coeffBits (W.N x)+7)) :=
  ((coeff h).add (Num.const 7)).add (extraOf (r.add (Num.const 1)))

theorem pointScales (h : Num W.env W.N) (r : Num W.env (fun x ↦ (W.N x).sqrt)) :
    Frame.Fields W (fun x ↦ Codec.pointFields.pack (W.N x)) := by
  have t := ((coeffUnit h).add (Shift.const 7)).add (unitOfExtra (r.add (Num.const 1)))
  have d := (Num.const 2).mul h
  have a := unitOfExtra (((Num.const 1).add d).add (Num.const 1))
  have b := unitOfExtra ((((Num.const 1).mul d).add d).add (Num.const 1))
  have c := unitOfExtra (((Num.const 2).mul d).mul d)
  exact ((Frame.Fields.single t.val).join (Frame.Fields.single a.val)).join
    ((Frame.Fields.single b.val).join (Frame.Fields.single c.val))

theorem centerSize (h : Num W.env W.N) :
    Num W.env (fun x ↦ sizeAt (W.N x)) :=
  ((Num.const 9).mul (denominator h)).mul (denominator h)

theorem centerScales (h : Num W.env W.N) :
    Frame.Fields W (fun x ↦ World.join
      [2^extra (sizeAt (W.N x)+sizeAt (W.N x)+1)]
      [2^extra (sizeAt (W.N x)+1+1)]) := by
  have t := centerSize h
  exact (Frame.Fields.single (unitOfExtra ((t.add t).add (Num.const 1))).val).join
    (Frame.Fields.single (unitOfExtra ((t.add (Num.const 1)).add (Num.const 1))).val)

end Scale
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
