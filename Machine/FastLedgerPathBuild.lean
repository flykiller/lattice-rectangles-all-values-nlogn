import FastLedgerFactorOrder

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
namespace Factors

variable {b : α → ℕ}

theorem countLoop (hb : Num W.env b) (hs : Packed W facts b)
    (hn : Num W.env n) (hl : ∀ x, n x < b x) :
    Counter.Loop W (fun x ↦ n x+1) (fun x ↦ Nat.clog 2 (b x)) (fun x ↦ arity (n x))
      (fun x ↦ after (n x)) := by
  refine ⟨hn.add (Num.const 1),Scale.ceilLog hb,fun x ↦ arityLe (hl x),
    fun x i _ ↦ Nat.lt_succ_of_le (afterLe ..),hn,?_,?_⟩
  · intro β U q i v h hi hu
    refine (Codec.testLt (Num.const 1) hu).eq ?_
    intro y
    simp only [active]
  · intro β U q i v h hi hu
    exact quotient (hs.extend v) hu (fun y ↦ (afterLe ..).trans_lt (hl _))

theorem lengthWrite (hb : Num W.env b) (hs : Packed W facts b)
    (hn : Num W.env n) (hl : ∀ x, n x < b x) :
    Issued W (fun x ↦ Codec.unsigned.pack (arity (n x)))
      (fun x ↦ 2*Nat.clog 2 (b x)+3) := by
  refine (countLoop hb hs hn hl).steps.bound ?_
  intro x _
  have := arityLe (hl x)
  omega

theorem pathLoop (hs : Packed W facts b) (hn : Num W.env n)
    (hl : ∀ x, n x < b x) (hi : Num W.env p) :
    Counter.Loop W (fun x ↦ n x+1) p p (fun x ↦ after (n x)) :=
  Counter.fixed (hn.add (Num.const 1)) hi (fun _ _ _ ↦ Nat.lt_succ_of_le (afterLe ..)) hn
    (fun v _ _ hu ↦ quotient (hs.extend v) hu (fun _ ↦ (afterLe ..).trans_lt (hl _)))

def row (l k : ℕ) := Array.ofFn fun i : Fin (Nat.clog 2 l) ↦ after k i.val

def record := Codec.unsigned.pair (Codec.unsigned.array 0)
def entry (l k : ℕ) := (arity k,row l k)
def charge (l : ℕ) :=
  let L := Nat.clog 2 l
  2*L+3+((2*L+3+3)*L+1)+1

theorem rowWrite (hb : Num W.env b) (hs : Packed W facts b)
    (hn : Num W.env n) (hl : ∀ x, n x < b x) :
    Issued W (fun x ↦ record.pack (entry (b x) (n x))) (fun x ↦ charge (b x)) := by
  refine Issued.next (F:=Codec.unsigned) (f:=fun x ↦ arity (n x))
    (ys:=fun x ↦ Codec.unsigned.arrayWords (row (b x) (n x)))
    (r:=fun x ↦ (2*Nat.clog 2 (b x)+3+3)*Nat.clog 2 (b x)+1)
    (lengthWrite hb hs hn hl) FixedWidth.unsigned.measured ?_
  intro β U q v _
  refine Issued.tabulate (E:=Codec.unsigned)
    (f:=fun y (i : Fin (Nat.clog 2 (b (q y)))) ↦ after (n (q y)) i.val)
    (t:=fun y ↦ 2*Nat.clog 2 (b (q y))+3) FixedWidth.unsigned.measured
    (v.number (Scale.ceilLog hb)) ?_
  intro γ T l i w hi hL
  have e := w.trans v
  refine (pathLoop (hs.extend e) (e.number hn) (fun z ↦ hl (q (l z))) hi).output.bound ?_
  intro z _
  have := hL z
  omega

end Factors
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
