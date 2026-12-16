import FastLedgerSheetsBank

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

def rows (ord wt : Bool) (N : ℕ) := Array.ofFn fun d : Fin (4*N.sqrt) ↦ bank ord wt N d.val
def archive (ord wt : Bool) := (bankCode.array #[]).via (rows ord wt)
def rowCost (N d : ℕ) := amount (d+1) (cost N d)

theorem measure (ord wt : Bool) : Measured (archive ord wt) :=
  Measured.via (Measured.array measureBank _) _

theorem space (ord wt : Bool) : Tapes.LinearSpace (archive ord wt) := by
  refine ⟨35849,?_⟩
  intro N hn
  change (bankCode.arrayWords (Array.ofFn fun i : Fin (4*N.sqrt) ↦ bank ord wt N i.val)).length ≤ _
  rw [Ledger.tabLength bankCode _ lineWidth (fun _ ↦ bankWidth ..)]
  have he : ∑ d ∈ range (4*N.sqrt), lineWidth d ≤ ∑ _ ∈ range (4*N.sqrt), (2221*(4*N.sqrt)+77) :=
    sum_le_sum (fun d hi ↦ (lineBound d).trans (by have := mem_range.mp hi; omega))
  rw [sum_const,card_range,smul_eq_mul] at he
  nlinarith only [hn,he,cutSquare N,Nat.sqrt_le_self N]

theorem time (hn : 2^32 ≤ N) :
    amount (4*N.sqrt) (rowCost N) ≤ 384605*(N*precision N) := by
  have he : ∑ d ∈ range (4*N.sqrt), rowCost N d ≤
      ∑ _ ∈ range (4*N.sqrt), (24028*(4*N.sqrt*precision N)+7*(4*N.sqrt+1)+1) := by
    refine sum_le_sum ?_
    intro d hd
    apply (bankCost N d).trans
    have hu := (mem_range.mp hd).le
    have := Nat.mul_le_mul_right (precision N) hu
    omega
  rw [sum_const,card_range,smul_eq_mul] at he
  rw [amountEq]
  have hp := Nat.le_mul_of_pos_right N (precisionPos N)
  nlinarith only [he,hn,Nat.mul_le_mul_right (precision N) (cutSquare N),cutSquare N,Nat.sqrt_le_self N,hp]

theorem run (h : Inputs W ord wt) : Issued.Total W (archive ord wt) := by
  apply Issued.total (t:=fun x ↦ amount (4*(W.N x).sqrt) (rowCost (W.N x)))
    _ 384605 (fun _ hn ↦ time hn)
  refine Issued.varTab (E:=bankCode) (C':=fun x ↦ rowCost (W.N x))
    (f:=fun x (i : Fin (4*(W.N x).sqrt)) ↦ bank ord wt (W.N x) i.val)
    measureBank ((Num.const 4).mul h.root) ?_
  intro β U q i v hi hv
  have g := issueBank (h.extend v) hi (fun y ↦ by rw [v.size];exact hv y)
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at g
  exact g

def built (ord wt : Bool) :=
  (Group.Combine.prepared.both (sources ord wt)).both (archive ord wt)

theorem recipe (ord wt : Bool) : Arena.Recipe (built ord wt) := by
  apply Issued.chain (Group.Combine.recipe.independent (prepare ord wt)) (measure ord wt) (space ord wt)
  intro α W h a
  exact run (loaded h a.split.1 a.split.2)

end Sheets
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
