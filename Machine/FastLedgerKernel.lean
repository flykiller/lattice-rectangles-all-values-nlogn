import FastLedgerTermsRead
import FastPrepPhase
import FastPrepExponential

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

theorem Issued.vec {z : α → VecZ} (h : V (SeriesWork.env W) z) :
    Issued W (fun x ↦ Codec.vec.pack (z x)) (fun x ↦ precision (W.N x)) := by
  refine ⟨(Values.vector h).writer.emit,?_⟩
  obtain ⟨c,hc⟩ := narrowPair (SeriesWork.realize h.re).narrow (SeriesWork.realize h.im).narrow
  obtain ⟨d,hd⟩ := (BSize.Linear.bit.mul c).power.add (LogWidth.fixed 2)
  exact ⟨d,fun x hx ↦ (BSize.vecWord (hc x hx)).up (hd _ hx)⟩

namespace Kernel
open Strand
variable {I J D A R : α → ℕ} {a' b' d' e' r l : ℕ} {ord wt : Bool}

def coeff (ord wt : Bool) (e j : ℕ) :=
  let z := Digits.phase e (j*1)
  if wt && !ord then Digits.momentAt (2*e) z else Digits.geomAt (2*e) z

def item (ord wt : Bool) (N e j : ℕ) :=
  (coeff ord wt e j).eval (Machine.magnitude N)

theorem generator (he : Num W.env D) (hj : Num W.env J) (hp : ∀ x, 0 < D x) (ord wt : Bool) :
    Generator W (fun x ↦ coeff ord wt (D x) (J x)) := by
  have ha := SeriesWork.phase (number he) (number (hj.mul (Num.const 1))) hp
  have ht := number ((Num.const 2).mul he)
  by_cases h : (wt && !ord) = true
  · simp only [coeff,ite_eq_left h]; exact ha.moment ht
  · simp only [coeff,ite_eq_right h]; exact ha.geom ht

theorem generate (h : Cook.Inputs W) (he : Num W.env D) (hj : Num W.env J)
    (hp : ∀ x, 0 < D x) (ord wt : Bool) :
    V (SeriesWork.env W) (fun x ↦ item ord wt (W.N x) (D x) (J x)) :=
  (generator he hj hp ord wt).eval _ (scalar (Windows.used h).unit.val)

theorem bound (he : Num W.env D) (ord wt : Bool) :
    Num W.env (fun x ↦ (coeff ord wt (D x) (J x)).bound) := by
  have hv := (Num.const 2).mul he
  by_cases h : (wt && !ord) = true
  · simp only [coeff,ite_eq_left h,Digits.momentAt,Digits.geomAt,Digits.mul,Digits.inv,Digits.phase]
    exact ((Num.const 1).mul hv).mul hv
  · simp only [coeff,ite_eq_right h,Digits.geomAt,Digits.mul,Digits.inv,Digits.phase]
    exact (Num.const 1).mul hv

end Kernel
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
