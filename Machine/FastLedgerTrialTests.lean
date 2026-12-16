import FastLedgerCandidate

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
namespace Trial
open Factors
variable {b : α → ℕ} {a' : α → ℕ}

def results (p a : ℕ) := Array.ofFn fun i : Fin (arity (p-1)) ↦ check p a i.val
def tests := Codec.unsigned.array 0
def rowCost (p P : ℕ) := (P+3)*arity (p-1)+1

theorem testAt (h : Info W b) (hp : Num W.env p) (hl : ∀ x, p x < b x)
    (hu : ∀ x, (p x).Prime) (ha : Num W.env a') (hi : Num W.env n)
    (he : ∀ x, n x < arity (p x-1)) :
    Num (SeriesWork.env W) (fun x ↦ check (p x) (a' x) (n x)) := by
  have ht := hp.sub (Num.const 1)
  have hq : Num W.env (fun x ↦ (CRT.bases (p x-1)).getD (n x) 1) := by
    refine (h.base ht (fun x ↦ (Nat.sub_le ..).trans_lt (hl x)) hi he).eq ?_
    intro x
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (he x),Option.getD_some]
  have hw := ModPower.compute (number ha) (number (ht.div hq)) (number hp) (fun x ↦ (hu x).pos)
  have one (i : ℕ) : (i:ℤ)=1 ↔ i=1 := by omega
  have hc : Z (SeriesWork.env W)
      (fun x ↦ if a' x ^ ((p x-1)/(CRT.bases (p x-1)).getD (n x) 1)%p x=1 then 1 else 0) :=
    (hw.val.equal (Z.const 1)).eq (by simp only [one,implies_true])
  exact Num.select hc (Num.const 0) (Num.const 1)

theorem writeTests (h : Info W b) (hp : Num W.env p) (hl : ∀ x, p x < b x)
    (hu : ∀ x, (p x).Prime) (ha : Num W.env a') :
    Issued W (fun x ↦ tests.pack (results (p x) (a' x)))
      (fun x ↦ rowCost (p x) (precision (W.N x))) := by
  refine Issued.tabulate (E:=Codec.unsigned)
    (f:=fun x (i : Fin (arity (p x-1))) ↦ check (p x) (a' x) i.val)
    (t:=fun x ↦ precision (W.N x)) FixedWidth.unsigned.measured
    (h.count (hp.sub (Num.const 1)) (fun x ↦ (Nat.sub_le ..).trans_lt (hl x))) ?_
  intro β U q i v hi he
  have ht := testAt (h.extend v) (v.number hp) (fun y ↦ hl (q y)) (fun y ↦ hu (q y))
    (v.number ha) hi he
  refine ⟨(Values.single ht.val).writer.emit.bound (fun y _ ↦ by rw [v.size]),?_⟩
  apply smallNatWord (Num.const 1)
  intro y
  unfold check
  split <;> decide

end Trial
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
