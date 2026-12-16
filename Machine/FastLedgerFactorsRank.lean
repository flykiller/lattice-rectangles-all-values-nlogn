import FastLedgerFactorsList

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
namespace FactorsList
open Ledger.Group
variable {I J D E R : α → ℕ} {a' b' d' e' r l : ℕ} {ord wt : Bool}

def table (d : ℕ) := Patch.row (d+2) (rank d)
theorem size (d : ℕ) : (table d).size = d+2 := Array.size_ofFn
theorem read (hi : i < d'+2) : (table d').getD i 0 = rank d' i := by
  simp [table,Patch.row,Array.getD_eq_getD_getElem?,hi]

theorem small (hd : Num W.env D) :
    Limited W (fun x ↦ Patch.code.pack (table (D x))) := by
  obtain ⟨d,h⟩ := Strand.Estimate.size (hd.add (Num.const 2))
  have g := (BSize.Linear.bit.mul d).power
  obtain ⟨c,hc⟩ := BSize.cost g g
  refine ⟨c,fun x hx ↦ Enclosed.up ?_ (hc _ hx)⟩
  apply Enclosed.tab (d:=Codec.unsigned)
    (f:=fun i : Fin (D x+2) ↦ rank (D x) i.val) _ (h _ hx)
  intro i
  refine Enclosed.single (z:=((rank (D x) i.val):ℤ)) ?_ (Nat.one_le_pow _ _ (by decide))
  rw [Int.natAbs_natCast]
  exact ((limit ..).trans i.isLt.le).trans (h x hx)

theorem issue (hd : Num W.env D) :
    Issued W (fun x ↦ Patch.code.pack (table (D x))) (fun x ↦ 5*(D x+2)+1) := by
  have ha : Sequential W Codec.unsigned 0 (fun x ↦ table (D x)) (fun _ ↦ 1) := by
    refine ⟨(hd.add (Num.const 2)).eq (fun x ↦ (size _).symm),?_,?_⟩
    · have h : Num W.env (fun x ↦ (table (D x)).getD 0 0) := (Num.const 0).eq (fun x ↦ by
        rw [read (by omega)];simp [rank,selected])
      exact (Fields.single h.val).writer.emit
    · intro β U q i v hi hl g
      have hh := v.number hd
      have hu (y : β) : i y + 1 < D (q y)+2 := (hl y).trans_eq (size _)
      have hr : Num U.env (fun y ↦ rank (D (q y)) (i y)) :=
        (g.eq (fun y ↦ read (Nat.lt_of_succ_lt (hu y)))).view
      have hnext : Num U.env (fun y ↦ (table (D (q y))).getD (i y+1) 0) :=
        (hr.add (Num.select (Sheets.mask hh hi).val (Num.const 1) (Num.const 0))).eq (fun y ↦ by
          rw [read (hu y),advanced,Sheets.active])
      exact (Fields.single hnext.val).writer.emit
  exact ⟨(ha.emit FixedWidth.unsigned.measured).bound (fun x _ ↦ by rw [size]),small hd⟩

theorem lookup (g : Packed W Patch.code (fun x ↦ table (D x))) (hi : Num W.env I)
    (hl : ∀ x, I x < D x+2) :
    Num W.env (fun x ↦ rank (D x) (I x)) :=
  (tabGet (E:=Codec.unsigned) (deflt:=0)
    (f:=fun x (i : Fin (D x+2)) ↦ rank (D x) i.val) g (fun x ↦ ⟨I x,hl x⟩) hi).view

end FactorsList
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
