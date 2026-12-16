import FastLedgerKernel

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
namespace Kernel
open Strand
variable {I J D A R : α → ℕ} {a' b' d' e' r l : ℕ} {ord wt : Bool}

def row (ord wt : Bool) (N e : ℕ) :=
  Array.ofFn fun j : Fin e ↦ item ord wt N e j.val

def rows (ord wt : Bool) (N : ℕ) :=
  Array.ofFn fun e : Fin (4*N.sqrt) ↦ row ord wt N e.val

def archive (ord wt : Bool) := (Codec.vecList.array #[]).via (rows ord wt)
def cost (N e : ℕ) := (precision N+3)*e+1

theorem measure (ord wt : Bool) : Measured (archive ord wt) :=
  Measured.via (Measured.array vectorMeasure _) _

theorem length (ord wt : Bool) (N e : ℕ) :
    (Codec.vecList.pack (row ord wt N e)).length = 3*e+1 := by
  rw [Strand.vectorWords,row,Array.size_ofFn]

theorem issue (h : Cook.Inputs W) (he : Num W.env D) (ord wt : Bool) :
    Issued W (fun x ↦ Codec.vecList.pack (row ord wt (W.N x) (D x)))
      (fun x ↦ cost (W.N x) (D x)) := by
  refine Issued.tabulate (E:=Codec.vec)
    (f:=fun x (j : Fin (D x)) ↦ item ord wt (W.N x) (D x) j.val)
    (t:=fun x ↦ precision (W.N x)) FixedWidth.vec.measured he ?_
  intro β U q j v hj hl
  have g := Issued.vec (generate (h.extend v) (v.number he) hj
    (fun y ↦ Nat.zero_lt_of_lt (hl y)) ord wt)
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at g
  exact g

theorem run (h : Cook.Inputs W) (ord wt : Bool) :
    Issued W (fun x ↦ (archive ord wt).pack (W.N x))
      (fun x ↦ amount (4*(W.N x).sqrt) (cost (W.N x))) := by
  refine Issued.varTab (E:=Codec.vecList) (C':=fun x ↦ cost (W.N x))
    (f:=fun x (i : Fin (4*(W.N x).sqrt)) ↦ row ord wt (W.N x) i.val)
    vectorMeasure ((Num.const 4).mul h.root) ?_
  intro β U q i v hi _
  have g := issue (h.extend v) hi ord wt
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at g
  exact g

theorem space (ord wt : Bool) : Tapes.LinearSpace (archive ord wt) := by
  refine ⟨57,?_⟩
  intro N hn
  change (Codec.vecList.arrayWords (Array.ofFn fun i : Fin (4*N.sqrt) ↦ row ord wt N i.val)).length ≤ _
  rw [Ledger.tabLength Codec.vecList _ (fun d ↦ 3*d+1) (fun _ ↦ length ..)]
  have he : ∑ d ∈ range (4*N.sqrt), (3*d+1) ≤ ∑ _ ∈ range (4*N.sqrt), (3*(4*N.sqrt)+1) :=
    sum_le_sum (fun _ hi ↦ by have := mem_range.mp hi;omega)
  rw [sum_const,card_range,smul_eq_mul] at he
  nlinarith only [hn,he,cutSquare N,Nat.sqrt_le_self N]

theorem time (hn : 2^32 ≤ N) : amount (4*N.sqrt) (cost N) ≤ 81*(N*precision N) := by
  have he : ∑ d ∈ range (4*N.sqrt), cost N d ≤ ∑ _ ∈ range (4*N.sqrt), cost N (4*N.sqrt) :=
    sum_le_sum (fun _ hd ↦ Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (mem_range.mp hd).le) 1)
  rw [sum_const,card_range,smul_eq_mul,cost] at he
  rw [amountEq]
  have hp := Nat.le_mul_of_pos_right N (precisionPos N)
  nlinarith only [he,hn,Nat.mul_le_mul_left (precision N+3) (cutSquare N),Nat.sqrt_le_self N,hp]

theorem recipe (ord wt : Bool) : Arena.Recipe (archive ord wt) := by
  refine Issued.recipe (measure ord wt) (space ord wt) ?_
  intro α W h
  exact Issued.total (run h ord wt) 81 (fun _ hn ↦ time hn)

end Kernel
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
