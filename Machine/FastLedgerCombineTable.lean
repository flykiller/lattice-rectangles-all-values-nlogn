import FastLedgerCombineInverse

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

def access (k : ℕ) := (count k, forward k)
def accessCode := Codec.unsigned.pair Patch.code
def accessCost (k : ℕ) := 2*arity k+3+time k+1

theorem measureAccess : Measured accessCode := Measured.pair Patch.measure _

theorem issueAccess (h : Powers.Data W b) (hp : Num W.env p) (hl : ∀ x, p x < b x) :
    Issued W (fun x ↦ accessCode.pack (access (p x))) (fun x ↦ accessCost (p x)) := by
  refine Issued.next (F:=Codec.unsigned) (f:=fun x ↦ count (p x))
    (ys:=fun x ↦ Patch.code.pack (forward (p x))) (r:=fun x ↦ time (p x))
    (writeCount h hp hl) FixedWidth.unsigned.measured ?_
  intro β U q v _
  exact write (h.extend v) (v.number hp) (fun y ↦ hl (q y))

theorem readCount (h : Packed W accessCode (fun x ↦ access (p x))) :
    Num W.env (fun x ↦ count (p x)) := h.split.1.view

theorem readForward (h : Packed W accessCode (fun x ↦ access (p x)))
    (hi : Num W.env n) (hl : ∀ x, n x < p x) :
    Num W.env (fun x ↦ index (p x) (n x)) := by
  have g : Packed W Patch.code (fun x ↦ forward (p x)) := h.split.2
  exact (tabGet (E:=Codec.unsigned) (deflt:=0)
    (f:=fun x (j : Fin (p x)) ↦ index (p x) j.val) g (fun x ↦ ⟨n x,hl x⟩) hi).view

theorem issueBackward (h : Packed W accessCode (fun x ↦ access (p x))) (hp : Num W.env p) :
    Issued W (fun x ↦ Patch.output.pack (backward (p x))) (fun x ↦ Patch.cost (count (p x)+1) (p x)) :=
  Patch.generate (a':=fun x ↦ index (p x)) ((readCount h).add (Num.const 1)) hp
    (fun v hi hl ↦ readForward (h.extend v) hi hl) (fun _ _ _ ↦ Nat.lt_succ_of_le (indexLe ..))

theorem readBackward (h : Packed W Patch.output (fun x ↦ backward (p x)))
    (hi : Num W.env n) (hl : ∀ x, n x < count (p x)) :
    Num W.env (fun x ↦ decode (p x) (n x)) :=
  Patch.lookup (p:=fun x ↦ count (p x)+1) (n:=p) (a':=fun x ↦ index (p x))
    h hi (fun x ↦ (hl x).trans (Nat.lt_succ_self _))

end Combine
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
