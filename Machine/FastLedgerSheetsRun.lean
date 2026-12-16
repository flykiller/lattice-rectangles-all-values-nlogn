import FastLedgerSheetsSum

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

def code := pair.pair Convolve.recipe
def page (j : Convolve.Job) := (parameters j,Convolve.page j)

theorem measured : Measured code := Measured.pair Convolve.measure _

theorem words (N d : ℕ) (hp : 0 < e') (ord wt : Bool) :
    (code.pack (page (job N d hp ord wt))).length = 2145*e'.totient+73 := by
  rw [code,page,Codec.pairLength,Convolve.pageSize,pair,parameters,Codec.pairLength,
    FixedWidth.unsigned,FixedWidth.unsigned]
  rw [show (job N d hp ord wt).shape = (Machine.Mixed.radix hp).shape from rfl,Machine.Mixed.sizeEq hp]
  omega

namespace At
variable (h : At W D E ord wt)
include h

theorem load (hh : UnitAt W (fun x ↦ (job (W.N x) (D x) (h.pos x) ord wt).work))
    (hi : Num W.env I) (hl : ∀ x, I x < (Machine.Mixed.radix (h.pos x)).shape.size) :
    let j := fun x ↦ job (W.N x) (D x) (h.pos x) ord wt
    V W.env (fun x ↦ ((j x).first (I x)).eval (j x).work) ∧
    V W.env (fun x ↦ ((j x).second (I x)).eval (j x).work) := by
  have he := fun x ↦ enough (h.hd x) (h.he x) (h.pos x) ord wt
  obtain ⟨a,b⟩ := h.source hi hl
  exact ⟨a.eval h.ctx hh.unit he,b.eval h.ctx hh.unit he⟩

theorem ready (g : Packed W pair (fun x ↦ parameters (job (W.N x) (D x) (h.pos x) ord wt))) :
    Convolve.Ready W (fun x ↦ job (W.N x) (D x) (h.pos x) ord wt) := by
  refine ⟨h.board,batch h.ctx,g.split.1.view,g.split.2.view,
    fun x hn ↦ sound hn (h.hd x) (h.he x) _ ord wt,?_⟩
  intro β U q i v hh hi hl
  have hg := (h.extend v).load (by rw [show U.N = fun y ↦ W.N (q y) from funext v.size];exact hh) hi hl
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at hg
  exact hg

theorem issue :
    Issued W (fun x ↦ code.pack (page (job (W.N x) (D x) (h.pos x) ord wt)))
      (fun x ↦ 24028*((E x).totient*precision (W.N x))) := by
  apply Issued.bound (t:=fun x ↦ 4*(E x).totient+7+24016*((E x).totient*precision (W.N x))+1)
  · refine Issued.next (F:=pair) (f:=fun x ↦ parameters (job (W.N x) (D x) (h.pos x) ord wt))
      (ys:=fun x ↦ Convolve.recipe.pack (Convolve.page (job (W.N x) (D x) (h.pos x) ord wt)))
      (r:=fun x ↦ 24016*((E x).totient*precision (W.N x))) h.write pairMeasure ?_
    intro β U q v g
    have hu := h.extend v
    have r := hu.ready (g.eq (fun y ↦ by rw [v.size]))
    have hg := (Convolve.batch r hu.pos (fun _ ↦ rfl) hu.limit).1
    rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at hg
    exact hg
  · intro x _
    have hl := Nat.totient_pos.mpr (h.pos x)
    have hh := Nat.le_mul_of_pos_right (E x).totient (precisionPos (W.N x))
    omega

end At
end Sheets
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
