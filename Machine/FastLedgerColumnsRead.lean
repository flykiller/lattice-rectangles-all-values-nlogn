import FastLedgerColumnsRun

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

theorem position (hd : 0 < d') (u : Poles.U d') :
    let i := Machine.Mixed.index (Machine.Mixed.tables hd) u
    i < d'.totient ∧ unitAt d' i = u := by
  dsimp only
  rw [unitAt,dite_eq_left hd,Machine.Mixed.tables,Machine.Mixed.indexEq hd]
  refine ⟨((Machine.Mixed.radix hd).code u).isLt.trans_eq (Machine.Mixed.sizeEq hd _),?_⟩
  rw [Machine.Mixed.readEq,Equiv.symm_apply_apply]

theorem fetch (g : Tapes.Present W (archive ord)) (hd : Num W.env D)
    (hl : ∀ x, D x ∈ Ico 1 (4*(W.N x).sqrt)) (hi : Num W.env I)
    (he : ∀ x, I x < (D x).totient) :
    V W.env (fun x ↦ value (W.N x) (D x) ord (unitAt (D x) (I x))) := by
  have hh : Packed W lineCode (fun x ↦ line (W.N x) (D x) ord) := (readAt g hd hl).split.2
  have a : Packed W pointCode (fun x ↦ point (W.N x) (D x) ord (unitAt (D x) (I x))) :=
    tabGet (E:=pointCode) (f:=fun x (i : Fin (D x).totient) ↦
      point (W.N x) (D x) ord (unitAt (D x) i.val))
      (deflt:=((Bins.Sum.data 0 (fun _ ↦ 0),Bins.Sum.data 0 (fun _ ↦ 0)),0)) hh
      (fun x ↦ ⟨I x,he x⟩) hi
  exact a.split.2.view

theorem read (g : Tapes.Present W (archive ord))
    (h : Group.Combine.Data W (fun x ↦ Group.Factors.span (W.N x)))
    (hd : Num W.env D) (hl : ∀ x, D x ∈ Ico 1 (4*(W.N x).sqrt))
    (u : ∀ x, Poles.U (D x)) (hu : Num W.env (fun x ↦ val (u x))) :
    V W.env (fun x ↦ (Machine.fastOrder (Machine.ops (W.N x)) (Memo.build (W.N x)) (W.N x) ord).read
      ⟨D x,u x⟩) := by
  have hp := fun x ↦ (mem_Ico.mp (hl x)).1
  have hv := h.fromUnit hd (fun x ↦ Nat.lt_succ_of_lt (mem_Ico.mp (hl x)).2) hp u hu
  apply (fetch g hd hl hv (fun x ↦ (position (hp x) (u x)).1)).eq
  intro x
  rw [(position (hp x) (u x)).2,Columns.eq (hl x)]

end Columns
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
