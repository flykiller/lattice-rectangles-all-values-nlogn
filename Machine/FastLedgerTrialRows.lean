import FastLedgerTrialReduce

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

def count (p : ℕ) := if p.Prime then p-1 else 0
def rows (p : ℕ) := Array.ofFn fun i : Fin (count p) ↦ checked p (p-(i.val+1))
def rowsCode := testCode.array (#[],0)
def choice (p : ℕ) := best p (count p)

theorem index (hi : i < count k) : k.Prime ∧ i < k-1 := by
  rw [count] at hi
  split at hi <;> first | exact ⟨by assumption,hi⟩ | omega

theorem elected (hp : k.Prime) : choice k = val (OddAxis.search k).1 := by
  rw [choice,count,ite_eq_left hp,selected hp]

theorem safe (hi : i ≤ count k) : best k i < k+2 := by
  by_cases h : k.Prime
  · rw [count,ite_eq_left h] at hi
    exact (bounded h hi).trans_le (Nat.le_add_right ..)
  · rw [count,ite_eq_right h] at hi
    rw [show i=0 by omega,initial];omega

theorem howMany (h : Info W b) (hp : Num W.env p) (hl : ∀ x, p x < b x) :
    Num W.env (fun x ↦ count (p x)) :=
  Num.select (h.prime hp hl) (hp.sub (Num.const 1)) (Num.const 0)

def sumCost (p P : ℕ) := (testCost p P+3)*count p+1

theorem writeRows (h : Info W b) (hp : Num W.env p) (hl : ∀ x, p x < b x) :
    Issued W (fun x ↦ rowsCode.pack (rows (p x)))
      (fun x ↦ sumCost (p x) (precision (W.N x))) := by
  refine Issued.tabulate (E:=testCode)
    (f:=fun x (i : Fin (count (p x))) ↦ checked (p x) (p x-(i.val+1)))
    (t:=fun x ↦ testCost (p x) (precision (W.N x))) Trial.measure (howMany h hp hl) ?_
  intro β U q i v hi hv
  have g := write (h.extend v) (v.number hp) (fun y ↦ hl (q y)) (fun y ↦ (index (hv y)).1)
    ((v.number hp).sub (hi.add (Num.const 1)))
  rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at g
  exact g

theorem readScore (h : Packed W rowsCode (fun x ↦ rows (p x))) (hi : Num W.env n)
    (hl : ∀ x, n x < count (p x)) :
    Num W.env (fun x ↦ score (p x) (p x-(n x+1)) (arity (p x-1))) := by
  have hu := tabGet (E:=testCode) (deflt:=(#[],0))
    (f:=fun x (i : Fin (count (p x))) ↦ checked (p x) (p x-(i.val+1))) h
    (fun x ↦ ⟨n x,hl x⟩) hi
  exact hu.view.2

end Trial
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
