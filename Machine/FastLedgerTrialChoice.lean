import FastLedgerTrialRows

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

theorem choose (h : Packed W rowsCode (fun x ↦ rows (p x))) (hp : Num W.env p)
    (hc : Num W.env (fun x ↦ count (p x))) :
    Issued W (fun x ↦ Codec.unsigned.pack (choice (p x))) (fun x ↦ 2*count (p x)+3) := by
  have g : Counter.Loop W (fun x ↦ p x+2) (fun x ↦ count (p x)) (fun x ↦ count (p x))
      (fun x ↦ best (p x)) := by
    refine Counter.fixed (hp.add (Num.const 2)) hc (fun _ _ hi ↦ safe hi) (Num.const 1) ?_
    intro β U q i v hl hi hv
    have hu := readScore (h.extend v) hi hl
    have one (i : ℕ) : (i:ℤ)=1 ↔ i=1 := by omega
    have ht : Z U.env (fun y ↦
        if score (p (q y)) (p (q y)-(i y+1)) (arity (p (q y)-1)) = 1 then 1 else 0) :=
      (hu.val.equal (Z.const 1)).eq (by simp only [one,implies_true])
    exact (Num.select ht ((v.number hp).sub (hi.add (Num.const 1))) hv).eq
      (fun y ↦ (advance (index (hl y)).2).symm)
  exact g.output

def item (p : ℕ) := (rows p,choice p)
def chart := rowsCode.pair Codec.unsigned
def fee (P p : ℕ) := sumCost p P + (2*count p+3)+1
def size (p : ℕ) := count p + count p*(2*arity (p-1)+3)+3

theorem chartMeasure : Measured chart :=
  Measured.pair FixedWidth.unsigned.measured rowsCode

theorem chartLength (p : ℕ) : (chart.pack (item p)).length = size p := by
  have hw : UniformWidth testCode (rows p) (2*arity (p-1)+3) :=
    UniformWidth.ofFn (f:=fun i : Fin (count p) ↦ checked p (p-(i.val+1))) (fun _ ↦ words ..)
  change (World.join (testCode.arrayWords (rows p)) (Codec.unsigned.pack (choice p))).length = _
  rw [World.join,List.length_cons,List.length_append,hw.length,rows,Array.size_ofFn,
    FixedWidth.unsigned,size]

theorem make (h : Info W b) (hp : Num W.env p) (hl : ∀ x, p x < b x) :
    Issued W (fun x ↦ chart.pack (item (p x))) (fun x ↦ fee (precision (W.N x)) (p x)) :=
  Issued.next (F:=rowsCode) (f:=fun x ↦ rows (p x))
    (ys:=fun x ↦ Codec.unsigned.pack (choice (p x))) (r:=fun x ↦ 2*count (p x)+3)
    (writeRows h hp hl) (Measured.array Trial.measure (#[],0))
      (fun v ht ↦ choose ht (v.number hp) (v.number (howMany h hp hl)))

end Trial
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
