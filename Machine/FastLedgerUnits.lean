import FastLedgerTwiddle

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
open Line.ZTransform
namespace Strand
open Spectrum

/-- Both the exponent and its binary unit are available in constant time. -/
structure UnitAt (W : World α) (n : α → ℕ) : Prop where
  num : Num W.env n
  unit : Shift W.env n

namespace UnitAt

theorem short (h : UnitAt W n) : Scale.Sized W n := Estimate.exponent h.unit

theorem power (h : UnitAt W n) : Num W.env (fun x ↦ 2^n x) := Scale.shift h.num h.short

theorem extend (h : UnitAt W n) (v : Extends U W q) : UnitAt U (fun y ↦ n (q y)) :=
  ⟨v.number h.num,v.scalar h.unit.val⟩

theorem fixed (i : ℕ) : UnitAt W (fun _ ↦ i) := ⟨Num.const i,Shift.const i⟩

theorem add (h : UnitAt W n) (g : UnitAt W p) : UnitAt W (fun x ↦ n x+p x) :=
  ⟨h.num.add g.num,h.unit.add g.unit⟩

theorem sub (h : UnitAt W n) (g : UnitAt W p) : UnitAt W (fun x ↦ n x-p x) :=
  ⟨h.num.sub g.num,h.unit.sub g.unit⟩

theorem guard (h : Num W.env n) : UnitAt W (fun x ↦ Digits.extra (n x)) :=
  ⟨Scale.extraOf h,Scale.unitOfExtra h⟩

theorem depth (h : Num W.env n) : UnitAt W (fun x ↦ Blue.level (n x)) := by
  have a := (Num.const 2).mul h
  refine ⟨Scale.ceilLog a,?_⟩
  exact (Scale.nextPower a).val.eq (by simp [Blue.level])

theorem margin (h : UnitAt W n) (g : Num W.env p) :
    UnitAt W (fun x ↦ Blue.margin (n x) (p x)) := by
  have hu : Num W.env (fun x ↦ 4^n x) := by
    refine (h.power.pow 2).eq (fun x ↦ ?_)
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    rfl
  exact guard (hu.mul (g.add (Num.const 2)))

end UnitAt
end Strand
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
