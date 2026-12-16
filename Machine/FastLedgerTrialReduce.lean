import FastLedgerTrialTests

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

def checked (p a : ℕ) := (results p a,score p a (arity (p-1)))
def testCode := tests.pair Codec.unsigned
def testCost (p P : ℕ) := rowCost p P + (2*arity (p-1)+3)+1

theorem measure : Measured testCode :=
  Measured.pair FixedWidth.unsigned.measured tests

theorem scoreStep (h : Packed W tests (fun x ↦ results (p x) (a' x)))
    (hi : Num W.env n) (hl : ∀ x, n x < arity (p x-1)) :
    Num W.env (fun x ↦ check (p x) (a' x) (n x)) := by
  have v : Codec.unsigned.ArrayView W (fun x ↦ results (p x) (a' x)) := h.view
  have u : Num W.env (fun x ↦ (results (p x) (a' x)).getD (n x) 0) := v.getD hi 0
  refine u.eq ?_
  intro x
  simp only [results,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left (hl x),
    Option.getD_some]

theorem reduce (h : Packed W tests (fun x ↦ results (p x) (a' x)))
    (hn : Num W.env (fun x ↦ arity (p x-1))) :
    Issued W (fun x ↦ Codec.unsigned.pack (score (p x) (a' x) (arity (p x-1))))
      (fun x ↦ 2*arity (p x-1)+3) := by
  have g : Counter.Loop W (fun _ ↦ 2) (fun x ↦ arity (p x-1)) (fun x ↦ arity (p x-1))
      (fun x ↦ score (p x) (a' x)) := by
    refine Counter.fixed (Num.const 2) hn (fun _ _ _ ↦ Nat.lt_succ_of_le (small ..))
      (Num.const 1) ?_
    intro β U q i v hl hi hv
    exact (hv.mul (scoreStep (h.extend v) hi hl)).eq (by intro y;rw [score])
  exact g.output

theorem write (h : Info W b) (hp : Num W.env p) (hl : ∀ x, p x < b x)
    (hu : ∀ x, (p x).Prime) (ha : Num W.env a') :
    Issued W (fun x ↦ testCode.pack (checked (p x) (a' x)))
      (fun x ↦ testCost (p x) (precision (W.N x))) := by
  have hn := h.count (hp.sub (Num.const 1)) (fun x ↦ (Nat.sub_le ..).trans_lt (hl x))
  exact Issued.next (F:=tests) (f:=fun x ↦ results (p x) (a' x))
    (ys:=fun x ↦ Codec.unsigned.pack (score (p x) (a' x) (arity (p x-1))))
    (r:=fun x ↦ 2*arity (p x-1)+3) (writeTests h hp hl hu ha)
    (Measured.array FixedWidth.unsigned.measured 0) (fun v ht ↦ reduce ht (v.number hn))

theorem words (p a : ℕ) : (testCode.pack (checked p a)).length = 2*arity (p-1)+3 := by
  change (World.join (Codec.unsigned.arrayWords (results p a))
    (Codec.unsigned.pack (score p a (arity (p-1))))).length = _
  rw [World.join,List.length_cons,List.length_append,FixedWidth.unsigned.length,
    results,Array.size_ofFn,FixedWidth.unsigned]
  omega

end Trial
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
