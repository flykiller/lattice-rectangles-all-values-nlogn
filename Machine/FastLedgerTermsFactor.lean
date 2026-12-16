import FastLedgerTermsFlag
import FastPacked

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
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Terms
open Strand
variable {b H I J D A R : α → ℕ} {a' b' d' e' r l : ℕ}
variable {ord wt variableSide : Bool} {u v : α → Digits.Code} {P Q : α → Prop}

theorem negation (h : Panel.Wire W u) : Panel.Wire W (fun x ↦ Digits.neg (u x)) :=
  ⟨h.bound,h.eval.neg⟩

theorem quotient (h : Panel.Wire W u) (hn : Num W.env n) :
    Panel.Wire W (fun x ↦ Digits.divide (u x) (n x)) :=
  h.mul ((Panel.Wire.num hn).inv (Num.const 1))

theorem firstAt (ha : Num W.env A) (hj : Num W.env J) (wt : Bool) :
    Panel.Wire W (fun x ↦ Digits.first wt (A x) (J x) 1 0) := by
  have one := Panel.Wire.num (W:=W) (Num.const 1)
  simp only [Digits.first,one_dvd,ite_true]
  cases wt
  · exact (quotient (negation one) ((Num.const 2).mul ha)).sub
      (quotient one ((Num.const 2).mul hj))
  · exact (quotient (Panel.Wire.num hj) ((Num.const 12).mul (ha.pow 2))).sub
      (quotient one ((Num.const 12).mul hj))

theorem secondAt (ha : Num W.env A) (hj : Num W.env J) (wt : Bool) :
    Panel.Wire W (fun x ↦ Digits.second wt (A x) (J x) 1 0) := by
  have one := Panel.Wire.num (W:=W) (Num.const 1)
  simp only [Digits.second,one_dvd,ite_true]
  cases wt
  · exact quotient one (ha.mul hj)
  · exact quotient (negation one) ((Num.const 2).mul (ha.pow 2))

theorem fixedAt (hd : Num W.env D) (ha : Num W.env A) (hj : Num W.env J) (ord wt : Bool) :
    Panel.Wire W (fun x ↦ Machine.constantPart ord wt (D x) (A x) (J x)) :=
  ((Flag.divides hd ha).both (Flag.divides hd hj)).choose
    ((Flag.fixed (ord = true)).choose (secondAt ha hj wt) (firstAt ha hj wt))
    (Panel.Wire.num (Num.const 0))

theorem variableAt (hd : Num W.env D) (ha : Num W.env A) (hj : Num W.env J) (ord wt : Bool) :
    Panel.Wire W (fun x ↦ Machine.variablePart ord wt (D x) (A x) (J x)) := by
  have one := Panel.Wire.num (W:=W) (Num.const 1)
  have zero := Panel.Wire.num (W:=W) (Num.const 0)
  have w := Flag.fixed (W:=W) (wt = true)
  have dj := Flag.divides hd hj
  exact (Flag.divides hd ha).choose
    (dj.choose zero ((Flag.fixed (ord = true)).choose
      (w.choose (quotient one (ha.pow 2)) zero)
      (w.choose (quotient (negation (Panel.Wire.num hj)) (ha.pow 2)) (quotient one ha))))
    ((dj.both (Flag.fixed (ord = false))).choose (quotient one hj) zero)

def factor (variableSide : Bool) := if variableSide then Machine.variablePart else Machine.constantPart

theorem factorAt (hd : Num W.env D) (ha : Num W.env A) (hj : Num W.env J)
    (variableSide ord wt : Bool) :
    Panel.Wire W (fun x ↦ factor variableSide ord wt (D x) (A x) (J x)) := by
  cases variableSide
  · exact fixedAt hd ha hj ord wt
  · exact variableAt hd ha hj ord wt

end Terms
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
