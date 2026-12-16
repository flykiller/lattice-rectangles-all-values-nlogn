import FastLedgerSheetsEntry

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

def prepared (N d e : ℕ) (ord wt : Bool) :=
  (Machine.prepare e).run (Terms.shelf ord wt N d) (Machine.coeffs N ord wt) d (batchBits N)

theorem weight (N d : ℕ) (he : 0 < e') (ord wt : Bool) :
    (prepared N d e' ord wt).bound =
      e'*((job N d he ord wt).a*(job N d he ord wt).b) := by
  simp only [prepared,Machine.prepare,Machine.uniformMethod,dite_eq_left he]
  rfl

theorem point (N d : ℕ) (he : 0 < e') (ord wt : Bool) (u : Poles.U d) :
    (prepared N d e' ord wt).value u =
      ZTransform.load (job N d he ord wt).result
        (Machine.Mixed.index (Machine.Mixed.tables he) (Machine.lower e' u)) := by
  simp only [prepared,Machine.prepare,Machine.uniformMethod,dite_eq_left he,job,Convolve.groupEq]
  rfl

theorem residue (he : e' ∈ divisors d') (u : Poles.U d') :
    val (Machine.lower e' u) = val u % e' := by
  let : NeZero e' := ⟨(block he).1.ne'⟩
  have hc : Nat.Coprime (u : ZMod d').val e' :=
    (valCoprime u).of_dvd_right (Nat.mem_divisors.mp (mem_filter.mp he).1).1
  simp only [Machine.lower,dite_eq_left hc,Poles.val,ZMod.coe_unitOfCoprime,ZMod.val_natCast]

theorem Ready.weight (h : Ready W ord wt) (hd : Num W.env D)
    (hl : ∀ x, D x < 4*(W.N x).sqrt) (he : Num W.env E) (hm : ∀ x, E x ∈ divisors (D x)) :
    Num W.env (fun x ↦ (prepared (W.N x) (D x) (E x) ord wt).bound) := by
  let j := fun x ↦ job (W.N x) (D x) (block (hm x)).1 ord wt
  have g : Packed W pair (fun x ↦ parameters (j x)) :=
    (entryAt h.contents hd hl he hm).split.1
  have ha : Num W.env (fun x ↦ (j x).a) := g.split.1.view
  have hb : Num W.env (fun x ↦ (j x).b) := g.split.2.view
  exact (he.mul (ha.mul hb)).eq (fun x ↦ (Sheets.weight _ _ (block (hm x)).1 ord wt).symm)

theorem Ready.value (h : Ready W ord wt) (hd : Num W.env D)
    (hl : ∀ x, D x < 4*(W.N x).sqrt) (he : Num W.env E) (hm : ∀ x, E x ∈ divisors (D x))
    (u : ∀ x, Poles.U (D x)) (hu : Num W.env (fun x ↦ val (u x))) :
    V W.env (fun x ↦ (prepared (W.N x) (D x) (E x) ord wt).value (u x)) := by
  let j := fun x ↦ job (W.N x) (D x) (block (hm x)).1 ord wt
  have g : Packed W Convolve.recipe (fun x ↦ Convolve.page (j x)) :=
    (entryAt h.contents hd hl he hm).split.2
  have ho : ∀ x, E x < Group.Factors.span (W.N x) :=
    fun x ↦ Nat.lt_succ_of_lt ((block (hm x)).2.trans_lt (hl x))
  have hi := h.groups.fromUnit he ho (fun x ↦ (block (hm x)).1) (fun x ↦ Machine.lower (E x) (u x))
    ((hu.mod he).eq (fun x ↦ (residue (hm x) _).symm))
  exact (Convolve.output g hi).eq (fun x ↦ (point _ _ (block (hm x)).1 ord wt (u x)).symm)

end Sheets
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
