import FastLedgerCombineDual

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

def entry (k : ℕ) := (access k, reverseSide k)
def entryCode := accessCode.pair reverseCode
def cost (P k : ℕ) := accessCost k+reverseCost P k+1

theorem measureEntry : Measured entryCode := Measured.pair measureReverse _

theorem lengthEntry (k : ℕ) : (entryCode.pack (entry k)).length = 2*k+4*count k+11 := by
  simp only [entryCode,entry,accessCode,access,reverseCode,reverseSide,backward,forward,
    Codec.pairLength,Patch.len,Patch.length]
  rw [FixedWidth.unsigned]
  omega

theorem issueEntry (h : Powers.Data W b) (hp : Num W.env p) (hl : ∀ x, p x < b x) :
    Issued W (fun x ↦ entryCode.pack (entry (p x))) (fun x ↦ cost (precision (W.N x)) (p x)) := by
  refine Issued.next (F:=accessCode) (f:=fun x ↦ access (p x))
    (ys:=fun x ↦ reverseCode.pack (reverseSide (p x)))
    (r:=fun x ↦ reverseCost (precision (W.N x)) (p x)) (issueAccess h hp hl) measureAccess ?_
  intro β U q v a
  have g := issueReverse a (v.number hp)
  rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at g
  exact g

def directory (l : ℕ) := Array.ofFn fun i : Fin l ↦ entry i.val
def archive := (entryCode.array (entry 0)).via directory

theorem measureArchive : Measured archive := Measured.via (Measured.array measureEntry _) _

theorem generate (h : Powers.Data W b) :
    Issued W (fun x ↦ archive.pack (b x)) (fun x ↦ amount (b x) (cost (precision (W.N x)))) := by
  refine Issued.varTab (E:=entryCode) (f:=fun x (i : Fin (b x)) ↦ entry i.val)
    (C':=fun x ↦ cost (precision (W.N x))) measureEntry h.size ?_
  intro β U q i v hi hl
  have g := issueEntry (h.extend v) hi hl
  rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at g
  exact g

end Combine
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
