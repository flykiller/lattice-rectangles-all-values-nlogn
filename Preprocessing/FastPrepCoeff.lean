import FastPrepFirstDone
import FastStoreDigits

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


theorem stages (h : Num W.env W.N) :
    Num W.env (fun x ↦ Safe.levels (W.N x)) :=
  ceilLog (((((Num.const 3).mul h).add (Num.const 1)).div (Num.const 2)).add (Num.const 1))

theorem exponent (h : Num W.env W.N) :
    Num W.env (fun x ↦ Safe.exponentBits (W.N x)) := by
  have a := ((Num.const 2).mul (precisionAt h)).add (Num.const 69)
  have b := (Num.const 125).mul (denominator h)
  exact ((((Num.const 126).mul a).mul h).add b |>.sub (Num.const 1)).div b

theorem work (h : Num W.env W.N) :
    Num W.env (fun x ↦ Safe.workBits (W.N x)) := by
  have p := (Num.const 4).add (exponent h)
  have s := stages h
  have t := ceilLog (s.add (Num.const 1))
  exact ((p.add t).max ((Num.const 4).add s)).add ((Num.const 4).add (s.mul (Num.const 3)))

theorem coeff (h : Num W.env W.N) :
    Num W.env (fun x ↦ coeffBits (W.N x)) :=
  (work h).add (((Num.const 3).mul (precisionAt h)).add (Num.const 12))

theorem extraOf (hn : Num W.env n) : Num W.env (fun x ↦ extra (n x)) :=
  ceilLog (((Num.const 4).mul hn).add (Num.const 4))

theorem unitOfExtra (hn : Num W.env n) : Shift W.env (fun x ↦ extra (n x)) := by
  have hu := nextPower (((Num.const 4).mul hn).add (Num.const 4))
  exact hu.val.eq (by intro; simp only [extra,Nat.cast_pow,Nat.cast_ofNat])

theorem unitOfLinear {a : ℕ → ℕ} (h : Num W.env (fun x ↦ a (W.N x)))
    (ha : BSize.Linear a) : Shift W.env (fun x ↦ a (W.N x)) := by
  obtain ⟨K,t⟩ := ha
  have g := shift h ⟨K,fun x hx ↦ t (W.N x) hx⟩
  exact g.val.eq (by intro; simp only [Nat.cast_pow,Nat.cast_ofNat])

theorem coeffUnit (h : Num W.env W.N) : Shift W.env (fun x ↦ coeffBits (W.N x)) :=
  unitOfLinear (coeff h) BSize.Linear.coeff

end Scale
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
