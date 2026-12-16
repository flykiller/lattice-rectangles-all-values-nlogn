import FastLedgerBinsSum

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
variable {u : ∀ x, Poles.U (D x)}

def component (N d : ℕ) (ord wt : Bool) (u : Poles.U d) (i : ℕ) :=
  (factor N d ord wt (FactorsList.element d i) u).eval (level N d ord wt)
def saved (N d : ℕ) (ord wt : Bool) (u : Poles.U d) :=
  Bins.Sum.data (FactorsList.count d) (component N d ord wt u)

def total (N d : ℕ) (ord wt : Bool) (u : Poles.U d) :=
  ∑ i ∈ range (FactorsList.count d), component N d ord wt u i

def digit (N d : ℕ) (ord wt : Bool) (u : Poles.U d) :=
  (output N d ord wt u).eval (requested N d ord wt)

theorem agree (hd : d' ∈ Ico 1 (4*N.sqrt)) (ord wt : Bool) (u : Poles.U d') :
    digit N d' ord wt u = ZTransform.shrink (2^3)
      ((head N d' ord wt).eval (requested N d' ord wt+3) +
       ZTransform.shrink (2^Digits.extra (FactorsList.count d')) (total N d' ord wt u)) := by
  rw [digit,same hd,calculate]
  simp only [Digits.add,Digits.combine,FactorsList.sum]
  rfl

theorem Data.component (h : Data W D ord) (wt : Bool)
    (hu : Num W.env (fun x ↦ val (u x))) (hi : Num W.env I)
    (hl : ∀ x, I x < FactorsList.count (D x)) :
    V W.env (fun x ↦ Columns.component (W.N x) (D x) ord wt (u x) (I x)) := by
  have he := FactorsList.access h.index hi hl
  have hm := fun x ↦ FactorsList.included (h.pos x) (hl x)
  have hg := (h.forMode wt).value h.d h.lt he hm u hu
  exact hg.shrink ((Sheets.batch h.left.ctx).unit.sub (h.level wt).unit).val

theorem Data.build (h : Data W D ord) (wt : Bool) (hu : Num W.env (fun x ↦ val (u x))) :
    Issued W (fun x ↦ Bins.Sum.code.pack (saved (W.N x) (D x) ord wt (u x)))
      (fun x ↦ Bins.Sum.time (FactorsList.count (D x))) := by
  refine Bins.Sum.issue (f:=fun x ↦ Columns.component (W.N x) (D x) ord wt (u x)) h.count ?_
  intro β U q i v hi hl
  have g := (h.extend v).component (u:=fun y ↦ u (q y)) wt (v.number hu) hi hl
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at g
  exact g

theorem Data.digit (h : Data W D ord) (wt : Bool)
    (g : Packed W Bins.Sum.code (fun x ↦ saved (W.N x) (D x) ord wt (u x))) :
    V W.env (fun x ↦ Columns.digit (W.N x) (D x) ord wt (u x)) := by
  have ht := Bins.Sum.fetch (n:=fun x ↦ FactorsList.count (D x))
    (f:=fun x ↦ Columns.component (W.N x) (D x) ord wt (u x)) g
  have hr := ht.shrink (UnitAt.guard h.count).unit.val
  exact (((h.headValue wt).add hr).shrink (Z.const (2^3))).eq
    (fun x ↦ (agree (h.valid x) ord wt (u x)).symm)

end Columns
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
