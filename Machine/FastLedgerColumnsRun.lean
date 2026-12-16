import FastLedgerColumnsBudget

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

theorem run (h : Inputs W ord) : Issued.Total W (archive ord) := by
  apply Issued.total (t:=fun x ↦ effort (W.N x)) _ 1841 (fun _ hn ↦ budget hn)
  have hc : Num W.env (fun x ↦ count (W.N x)) :=
    ((Num.const 4).mul h.left.root).sub (Num.const 1)
  refine Issued.varTab (E:=tape) (C':=fun x i ↦ time (W.N x) (1+i))
    (f:=fun x (i : Fin (count (W.N x))) ↦ block (W.N x) (1+i.val) ord) measureTape hc ?_
  intro β U q i v hi hv
  have hr : Row U (fun y ↦ 1+i y) ord := by
    refine ⟨h.extend v,(Num.const 1).add hi,?_⟩
    intro y
    have := hv y
    rw [count] at this
    rw [v.size,mem_Ico]
    omega
  have g := hr.build
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at g
  exact g

theorem readAt (g : Tapes.Present W (archive ord)) (hd : Num W.env D)
    (hl : ∀ x, D x ∈ Ico 1 (4*(W.N x).sqrt)) :
    Packed W tape (fun x ↦ block (W.N x) (D x) ord) := by
  have hi (x : α) : D x-1 < count (W.N x) := by
    have := mem_Ico.mp (hl x)
    unfold count
    omega
  have r := tabGet (E:=tape) (deflt:=block 1 1 ord)
    (f:=fun x (i : Fin (count (W.N x))) ↦ block (W.N x) (1+i.val) ord)
    g (fun x ↦ ⟨D x-1,hi x⟩) (hd.sub (Num.const 1))
  exact r.eq (fun x ↦ by dsimp only; rw [Nat.add_sub_of_le (mem_Ico.mp (hl x)).1])

end Columns
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
