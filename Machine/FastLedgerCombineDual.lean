import FastLedgerCombineTable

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

def reverseSide (k : ℕ) := (backward k, Patch.row (count k) (dual k))
def reverseCode := Patch.output.pair Patch.code
def reverseCost (P k : ℕ) := Patch.cost (count k+1) k + ((P+3)*count k+1)+1

theorem measureReverse : Measured reverseCode := Measured.pair Patch.measure _

theorem issueDual (h : Packed W Patch.output (fun x ↦ backward (p x))) (hp : Num W.env p)
    (hc : Num W.env (fun x ↦ count (p x))) :
    Issued W (fun x ↦ Patch.code.pack (Patch.row (count (p x)) (dual (p x))))
      (fun x ↦ (precision (W.N x)+3)*count (p x)+1) := by
  refine Issued.tabulate (E:=Codec.unsigned)
    (f:=fun x (i : Fin (count (p x))) ↦ dual (p x) i.val) (t:=fun x ↦ precision (W.N x))
    FixedWidth.unsigned.measured hc ?_
  intro β U q i v hi hl
  have hh := readBackward (h.extend v) hi hl
  have hd := (v.number hp).max (Num.const 1)
  have he (k : ℕ) : 0 < max k 1 := by omega
  have hu := ModPower.compute (number hh) (number ((v.number hc).sub (Num.const 1)))
    (number hd) (fun _ ↦ he _)
  exact ⟨(Values.single hu.val).writer.emit.bound (fun y _ ↦ by rw [v.size]),
    smallNatWord hd (fun _ ↦ (Nat.mod_lt _ (he _)).le)⟩

theorem issueReverse (h : Packed W accessCode (fun x ↦ access (p x))) (hp : Num W.env p) :
    Issued W (fun x ↦ reverseCode.pack (reverseSide (p x)))
      (fun x ↦ reverseCost (precision (W.N x)) (p x)) := by
  refine Issued.next (F:=Patch.output) (f:=fun x ↦ backward (p x))
    (ys:=fun x ↦ Patch.code.pack (Patch.row (count (p x)) (dual (p x))))
    (r:=fun x ↦ (precision (W.N x)+3)*count (p x)+1)
    (issueBackward h hp) Patch.measured ?_
  intro β U q v a
  have g := issueDual a (v.number hp) (v.number (readCount h))
  rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at g
  exact g

theorem readDual (h : Packed W reverseCode (fun x ↦ reverseSide (p x)))
    (hi : Num W.env n) (hl : ∀ x, n x < count (p x)) :
    Num W.env (fun x ↦ dual (p x) (n x)) := by
  have g : Packed W Patch.code (fun x ↦ Patch.row (count (p x)) (dual (p x))) := h.split.2
  exact (tabGet (E:=Codec.unsigned) (deflt:=0)
    (f:=fun x (j : Fin (count (p x))) ↦ dual (p x) j.val) g (fun x ↦ ⟨n x,hl x⟩) hi).view

end Combine
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
