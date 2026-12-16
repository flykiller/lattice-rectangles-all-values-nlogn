import FastLedgerSheetsRead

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
namespace Sheets
open Strand
variable {I J D E R : α → ℕ} {a' b' d' e' r l : ℕ} {ord wt : Bool}

def pair := Codec.unsigned.pair Codec.unsigned
def parameters (j : Convolve.Job) := (j.a,j.b)
theorem pairMeasure : Measured pair := Measured.pair FixedWidth.unsigned.measured _

theorem upper (h : Cook.Inputs W) : Num W.env (fun x ↦ 2^(6*(precision (W.N x)+3))) := by
  have hn := (Num.const 6).mul (h.digits.add (Num.const 3))
  have he := (BSize.Linear.bit.add (BSize.Linear.fixed 3)).mul 6
  exact Scale.shift hn (by
    obtain ⟨d,hd⟩ := he
    exact ⟨d,fun x hx ↦ hd (W.N x) hx⟩)

namespace At
variable (h : At W D E ord wt)
include h

theorem first (hi : Num W.env I)
    (hl : ∀ x, I x < (Machine.Mixed.radix (h.pos x)).shape.size) :
    Num W.env (fun x ↦ ((job (W.N x) (D x) (h.pos x) ord wt).first (I x)).bound) :=
  (h.source hi hl).1.bound

theorem second (hi : Num W.env I)
    (hl : ∀ x, I x < (Machine.Mixed.radix (h.pos x)).shape.size) :
    Num W.env (fun x ↦ ((job (W.N x) (D x) (h.pos x) ord wt).second (I x)).bound) :=
  (h.source hi hl).2.bound

theorem write :
    Issued W (fun x ↦ pair.pack (parameters (job (W.N x) (D x) (h.pos x) ord wt)))
      (fun x ↦ 4*(E x).totient+7) := by
  let j := fun x ↦ job (W.N x) (D x) (h.pos x) ord wt
  have ha := Issued.sum (f:=fun x i ↦ ((j x).first i).bound) h.board.size (upper h.ctx)
    (fun x ↦ ((totals (W.N x) (D x) (h.pos x) ord wt).1).trans_le
      (ceiling (h.hd x) (h.he x) (h.pos x) ord wt).1) (by
      intro β U q i v hi hl
      have g := (h.extend v).first hi hl
      rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at g
      exact g)
  have hb := Issued.sum (f:=fun x i ↦ ((j x).second i).bound) h.board.size (upper h.ctx)
    (fun x ↦ ((totals (W.N x) (D x) (h.pos x) ord wt).2).trans_le
      (ceiling (h.hd x) (h.he x) (h.pos x) ord wt).2) (by
      intro β U q i v hi hl
      have g := (h.extend v).second hi hl
      rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at g
      exact g)
  have hx : Issued W (fun x ↦ Codec.unsigned.pack (j x).a)
      (fun x ↦ 2*(Machine.Mixed.radix (h.pos x)).shape.size+3) :=
    ha.eq (fun x ↦ congrArg _ (totals (W.N x) (D x) (h.pos x) ord wt).1)
  have hy : Issued W (fun x ↦ Codec.unsigned.pack (j x).b)
      (fun x ↦ 2*(Machine.Mixed.radix (h.pos x)).shape.size+3) :=
    hb.eq (fun x ↦ congrArg _ (totals (W.N x) (D x) (h.pos x) ord wt).2)
  exact (Issued.pair FixedWidth.unsigned.measured hx hy).bound (fun x _ ↦ by
    rw [Machine.Mixed.sizeEq (h.pos x)];omega)

end At
end Sheets
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
