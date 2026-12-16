import FastLedgerColumnsIndex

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

def entry (N d : ℕ) (ord : Bool) :=
  (FactorsList.entry d,contribution N d ord false,contribution N d ord true)
def code := FactorsList.code.pair Sheets.pair

def fee (d : ℕ) := 12*d+27+(4*FactorsList.count d+7)+1

theorem measure : Measured code := Measured.pair Sheets.pairMeasure _
theorem length (N d : ℕ) (ord : Bool) : (code.pack (entry N d ord)).length = 4*d+17 := by
  rw [code,entry,Codec.pairLength,FactorsList.length,Sheets.pair,
    Codec.pairLength,FixedWidth.unsigned,FixedWidth.unsigned]

theorem Row.initialize (h : Row W D ord) :
    Issued W (fun x ↦ code.pack (entry (W.N x) (D x) ord)) (fun x ↦ fee (D x)) := by
  refine Issued.next (F:=FactorsList.code) (f:=fun x ↦ FactorsList.entry (D x))
    (ys:=fun x ↦ Sheets.pair.pack (contribution (W.N x) (D x) ord false,
      contribution (W.N x) (D x) ord true)) (r:=fun x ↦ 4*FactorsList.count (D x)+7)
      (FactorsList.build h.d) FactorsList.measure ?_
  intro β U q v g
  have ha : Indexed U (fun y ↦ D (q y)) ord := ⟨h.extend v,g⟩
  have hh := Issued.pair FixedWidth.unsigned.measured (ha.charge false) (ha.charge true)
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at hh
  exact hh.bound (by intro y _; omega)

structure Data (W : World α) (D : α → ℕ) (ord : Bool) : Prop extends indexed : Indexed W D ord where
  charges : ∀ wt, Num W.env (fun x ↦ contribution (W.N x) (D x) ord wt)

theorem load (h : Row W D ord) (g : Packed W code (fun x ↦ entry (W.N x) (D x) ord)) :
    Data W D ord := by
  refine ⟨⟨h,g.split.1⟩,?_⟩
  intro wt
  cases wt
  · exact g.split.2.split.1.view
  · exact g.split.2.split.2.view

theorem Data.extend (h : Data W D ord) (v : Extends U W q) :
    Data U (fun y ↦ D (q y)) ord :=
  ⟨h.indexed.extend v,fun wt ↦ (v.number (h.charges wt)).eq (fun y ↦ by rw [v.size])⟩

theorem Data.head (h : Data W D ord) (wt : Bool) :
    Terms.Stored W (fun x ↦ Columns.head (W.N x) (D x) ord wt) :=
  Terms.head (h.forMode wt).rows h.d h.valid

theorem Data.weight (h : Data W D ord) (wt : Bool) :
    Num W.env (fun x ↦ Columns.weight (W.N x) (D x) ord wt) :=
  (h.head wt).bound.add (h.charges wt)

end Columns
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
