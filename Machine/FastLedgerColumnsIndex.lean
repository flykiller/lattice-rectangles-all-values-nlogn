import FastLedgerColumns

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

structure Inputs (W : World α) (ord : Bool) : Prop where
  left : Sheets.Ready W ord false
  right : Sheets.Ready W ord true

theorem Inputs.extend (h : Inputs W ord) (v : Extends U W q) : Inputs U ord :=
  ⟨h.left.extend v,h.right.extend v⟩

theorem Inputs.forMode (h : Inputs W ord) (wt : Bool) : Sheets.Ready W ord wt := by
  cases wt
  · exact h.left
  · exact h.right

structure Row (W : World α) (D : α → ℕ) (ord : Bool) : Prop extends data : Inputs W ord where
  d : Num W.env D
  valid : ∀ x, D x ∈ Ico 1 (4*(W.N x).sqrt)

structure Indexed (W : World α) (D : α → ℕ) (ord : Bool) : Prop extends row : Row W D ord where
  index : Packed W FactorsList.code (fun x ↦ FactorsList.entry (D x))

theorem Row.extend (h : Row W D ord) (v : Extends U W q) :
    Row U (fun y ↦ D (q y)) ord :=
  ⟨h.data.extend v,v.number h.d,fun y ↦ by rw [v.size]; exact h.valid _⟩

theorem Indexed.extend (h : Indexed W D ord) (v : Extends U W q) :
    Indexed U (fun y ↦ D (q y)) ord :=
  ⟨h.row.extend v,h.index.extend v⟩

theorem Row.pos (h : Row W D ord) (x : α) : 0 < D x := (mem_Ico.mp (h.valid x)).1
theorem Row.lt (h : Row W D ord) (x : α) : D x < 4*(W.N x).sqrt :=
  (mem_Ico.mp (h.valid x)).2

theorem Row.ceiling (h : Row W D ord) :
    Num W.env (fun x ↦ 2^(11*(precision (W.N x)+3)+3)) := by
  have hn := ((Num.const 11).mul (h.left.digits.add (Num.const 3))).add (Num.const 3)
  obtain ⟨d,hd⟩ := ((BSize.Linear.bit.add (BSize.Linear.fixed 3)).mul 11).add (BSize.Linear.fixed 3)
  exact Scale.shift hn ⟨d,fun x hx ↦ hd (W.N x) hx⟩

namespace Indexed
variable (h : Indexed W D ord)
include h

theorem count : Num W.env (fun x ↦ FactorsList.count (D x)) :=
  FactorsList.number h.index h.d

theorem charge (wt : Bool) :
    Issued W (fun x ↦ Codec.unsigned.pack (contribution (W.N x) (D x) ord wt))
      (fun x ↦ 2*FactorsList.count (D x)+3) := by
  let f := fun x j ↦ (Sheets.prepared (W.N x) (D x) (FactorsList.element (D x) j) ord wt).bound
  have he (x : α) : contribution (W.N x) (D x) ord wt =
      ∑ j ∈ range (FactorsList.count (D x)), f x j := FactorsList.sum ..
  have hu (x : α) : (∑ j ∈ range (FactorsList.count (D x)), f x j) ≤ 2^(11*(precision (W.N x)+3)+3) := by
    rw [← he]
    exact (Nat.le_add_left _ _).trans (cap (h.valid x) ord wt)
  have gr := Issued.sum (f:=f) h.count h.ceiling hu (by
    intro β U q i v hi hv
    have hg := (h.forMode wt).extend v
    have ht := hg.weight (v.number h.d) (h.extend v).lt (FactorsList.access (h.index.extend v) hi hv)
      (fun y ↦ FactorsList.included (h.pos _) (hv y))
    rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at ht
    exact ht)
  exact gr.eq (fun x ↦ congrArg _ (he x).symm)

end Indexed
end Columns
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
