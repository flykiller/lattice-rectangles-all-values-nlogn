import FastLedgerCombineNum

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
namespace Group
open Machine Machine.Mixed
variable {e' d' l r p' : ℕ}

namespace Combine
open Factors
variable {b : α → ℕ} {a' : α → ℕ} {ps : List ℕ}

theorem loop (h : Powers.Data W b) (hp : Num W.env p) (hl : ∀ x, p x < b x) (hi : Num W.env n) :
    Counter.Loop W (fun x ↦ (p x+2)*(p x+2)) (fun x ↦ arity (p x))
      (fun x ↦ arity (p x)) (fun x ↦ state (p x) (n x)) := by
  have hd := hp.add (Num.const 2)
  have hc := h.count hp hl
  refine Counter.fixed (hd.mul hd) hc (fun _ _ _ ↦ upper ..)
    (hd.eq (fun x ↦ (zero ..).symm)) ?_
  intro β U q i v he hj ha
  have ht := (v.number hc).sub (hj.add (Num.const 1))
  exact (cellNum (h.extend v) (v.number hp) (fun y ↦ hl (q y)) (v.number hi)
    ht (fun y ↦ valid (he y)) ha).eq (fun y ↦ (step (he y) _).symm)

theorem writeCount (h : Powers.Data W b) (hp : Num W.env p) (hl : ∀ x, p x < b x) :
    Issued W (fun x ↦ Codec.unsigned.pack (count (p x))) (fun x ↦ 2*arity (p x)+3) := by
  refine (loop h hp hl (Num.const 0)).map (hp.add (Num.const 1)) (fun x ↦ limit _) ?_
  intro β U q v _ hs
  exact (hs.div ((v.number hp).add (Num.const 2))).eq (fun y ↦ (last ..).1)

theorem writeIndex (h : Powers.Data W b) (hp : Num W.env p) (hl : ∀ x, p x < b x)
    (hi : Num W.env n) : Issued W (fun x ↦ Codec.unsigned.pack (index (p x) (n x)))
      (fun x ↦ 2*arity (p x)+3) := by
  refine (loop h hp hl hi).map (hp.add (Num.const 1)) (fun x ↦ (indexLe ..).trans (limit _)) ?_
  intro β U q v _ hs
  exact (hs.mod ((v.number hp).add (Num.const 2))).eq (fun y ↦ (last ..).2)

def forward (k : ℕ) := Patch.row k (index k)
def time (k : ℕ) := (2*arity k+3+3)*k+1

theorem write (h : Powers.Data W b) (hp : Num W.env p) (hl : ∀ x, p x < b x) :
    Issued W (fun x ↦ Patch.code.pack (forward (p x))) (fun x ↦ time (p x)) := by
  refine Issued.tabulate (E:=Codec.unsigned)
    (f:=fun x (i : Fin (p x)) ↦ index (p x) i.val) (t:=fun x ↦ 2*arity (p x)+3)
    FixedWidth.unsigned.measured hp ?_
  intro β U q i v hi _
  exact writeIndex (h.extend v) (v.number hp) (fun y ↦ hl (q y)) hi

end Combine
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
