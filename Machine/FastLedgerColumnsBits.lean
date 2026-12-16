import FastLedgerColumnsData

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
namespace Columns
open Strand
variable {I J D E R : α → ℕ} {a' b' d' e' r l : ℕ} {ord wt : Bool}

def outer (N d : ℕ) (ord : Bool) :=
  Digits.extra (weight N d ord false+weight N d ord true*1+1+1)
def inner (N d : ℕ) (ord : Bool) :=
  Digits.extra (weight N d ord true+1+1)

def stage (N d : ℕ) (ord : Bool) := Memo.floorBits N + outer N d ord
def requested (N d : ℕ) (ord wt : Bool) :=
  if wt then stage N d ord+3+inner N d ord else stage N d ord+3
def level (N d : ℕ) (ord wt : Bool) :=
  requested N d ord wt+3+Digits.extra (FactorsList.count d)

theorem reserve (hd : d' ∈ Ico 1 (4*N.sqrt)) (ord wt : Bool) :
    requested N d' ord wt ≤ Machine.readBits N := by
  have ha := cap hd ord false
  have hb := cap hd ord true
  have h₁ := (((ha.plus (hb.times capOne)).plus capOne).plus capOne).extraBound
  have h₂ := ((hb.plus capOne).plus capOne).extraBound
  unfold requested stage outer inner Machine.readBits
  split <;> omega

theorem sufficient (hd : d' ∈ Ico 1 (4*N.sqrt)) (ord wt : Bool) :
    level N d' ord wt+2 ≤ batchBits N ∧
    requested N d' ord wt+3+2 ≤ Machine.magnitude N := by
  have hh := reserve hd ord wt
  have hm := Machine.reserve hd
  rw [level,show FactorsList.count d' = (Machine.factors d').length from rfl]
  rw [Machine.readBits] at hh
  rw [Machine.readBits] at hm
  rw [Machine.magnitude]
  omega

namespace Data
variable (h : Data W D ord)
include h

theorem outer : UnitAt W (fun x ↦ Columns.outer (W.N x) (D x) ord) :=
  UnitAt.guard ((((h.weight false).add ((h.weight true).mul (Num.const 1))).add (Num.const 1)).add (Num.const 1))

theorem inner : UnitAt W (fun x ↦ Columns.inner (W.N x) (D x) ord) :=
  UnitAt.guard (((h.weight true).add (Num.const 1)).add (Num.const 1))

theorem stage : UnitAt W (fun x ↦ Columns.stage (W.N x) (D x) ord) :=
  (Windows.floor h.left.ctx).add h.outer

theorem requested (wt : Bool) : UnitAt W (fun x ↦ Columns.requested (W.N x) (D x) ord wt) := by
  cases wt
  · exact h.stage.add (UnitAt.fixed 3)
  · exact (h.stage.add (UnitAt.fixed 3)).add h.inner

theorem level (wt : Bool) : UnitAt W (fun x ↦ Columns.level (W.N x) (D x) ord wt) :=
  ((h.requested wt).add (UnitAt.fixed 3)).add (UnitAt.guard h.count)

theorem headValue (wt : Bool) :
    V W.env (fun x ↦ (Columns.head (W.N x) (D x) ord wt).eval
      (Columns.requested (W.N x) (D x) ord wt+3)) :=
  (h.head wt).eval h.left.ctx ((h.requested wt).unit.add (Shift.const 3))
    (fun x ↦ (sufficient (h.valid x) ord wt).2)

end Data
end Columns
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
