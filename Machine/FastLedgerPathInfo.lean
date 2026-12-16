import FastLedgerPathBuild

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

def entries (l : ℕ) := Array.ofFn fun i : Fin l ↦ entry l i.val
def directory := (facts.pair (record.array (0,#[]))).via (fun l ↦ (l,entries l))
def time (l : ℕ) := firstCost l+firstCost l+1+((charge l+3)*l+1)+1

theorem measureRecord : Measured record :=
  Measured.pair (Measured.array FixedWidth.unsigned.measured 0) Codec.unsigned

theorem measured : Measured directory :=
  Measured.via (Measured.pair (Measured.array measureRecord (0,#[])) facts) _

theorem issue (hb : Num W.env n) :
    Issued W (fun x ↦ directory.pack (n x)) (fun x ↦ time (n x)) := by
  refine Issued.next (F:=facts) (f:=n) (ys:=fun x ↦ record.arrayWords (entries (n x)))
    (r:=fun x ↦ (charge (n x)+3)*n x+1) (make hb) measureFacts ?_
  intro β U q v h
  refine Issued.tabulate (E:=record) (f:=fun y (i : Fin (n (q y))) ↦ entry (n (q y)) i.val)
    (t:=fun y ↦ charge (n (q y))) measureRecord (v.number hb) ?_
  intro γ T l i w hi hl
  exact rowWrite ((w.trans v).number hb) (h.extend w) hi hl

theorem entrySize (l k : ℕ) : (record.pack (entry l k)).length = 2*Nat.clog 2 l+3 := by
  change (World.join [(arity k:ℤ)] (Codec.unsigned.arrayWords (row l k))).length = _
  rw [World.join,List.length_cons,List.length_append,FixedWidth.unsigned.length,
    row,Array.size_ofFn]
  simp only [List.length_cons,List.length_nil];omega

theorem directorySize (l : ℕ) :
    (directory.pack l).length = 4*l+3+(l+l*(2*Nat.clog 2 l+3)+1)+1 := by
  have hw : UniformWidth record (entries l) (2*Nat.clog 2 l+3) :=
    UniformWidth.ofFn (f:=fun i : Fin l ↦ entry l i.val) (fun _ ↦ entrySize ..)
  change (World.join (facts.pack l) (record.arrayWords (entries l))).length = _
  rw [World.join,List.length_cons,List.length_append,words,hw.length,entries,Array.size_ofFn]

structure Info (W : World α) (n : α → ℕ) : Prop where
  size : Num W.env n
  table : Packed W directory n

namespace Info
variable (h : Info W n)
include h

theorem extend (v : Extends U W q) : Info U (fun y ↦ n (q y)) :=
  ⟨v.number h.size,h.table.extend v⟩

theorem unpack : Packed W facts n ∧
    Packed W (record.array (0,#[])) (fun x ↦ entries (n x)) :=
  Packed.split (e:=facts) (d:=record.array (0,#[])) (z:=fun x ↦ (n x,entries (n x))) h.table

theorem get (hp : Num W.env p) (hl : ∀ x, p x < n x) :
    Packed W record (fun x ↦ entry (n x) (p x)) :=
  tabGet (E:=record) (deflt:=(0,#[])) (f:=fun x (i : Fin (n x)) ↦ entry (n x) i.val)
    h.unpack.2 (fun x ↦ ⟨p x,hl x⟩) hp

theorem count (hp : Num W.env p) (hl : ∀ x, p x < n x) :
    Num W.env (fun x ↦ arity (p x)) := (h.get hp hl).view.1

theorem prime (hp : Num W.env p) (hl : ∀ x, p x < n x) :
    Z W.env (fun x ↦ if (p x).Prime then 1 else 0) :=
  primeTest (both h.unpack.1).1 hp hl

end Info
end Factors
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
