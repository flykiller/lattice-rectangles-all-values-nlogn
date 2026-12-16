import FastLedgerBinsIssue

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
namespace Terms
open Strand
variable {b H I J D A R : α → ℕ} {a' b' d' e' r l : ℕ}
variable {ord wt variableSide : Bool} {u v : α → Digits.Code} {P Q : α → Prop}
namespace Scan
variable {d'' : ℕ} {p' : Pair}

def sample (B : ℕ) (u : Digits.Code) : Bins.Sample := (u.bound,u.eval B)

def stream (variableSide ord wt : Bool) (N d i : ℕ) : Bins.Sample :=
  if valid N d i then sample (indexBits N d) (term variableSide ord wt N d (pair N d i)) else 0

def address (variableSide : Bool) (N d i : ℕ) :=
  if variableSide then Fast.slot d (pair N d i) else 0

theorem within (variableSide : Bool) (N d i : ℕ) (hi : i < size N d) :
    address variableSide N d i < d+1 := by
  by_cases hd : d = 0
  · simp [hd,size] at hi
  rw [address]
  split
  · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hd)).trans (Nat.lt_succ_self _)
  · omega

def format := Codec.unsigned.pair Codec.vec

theorem contribution (h : Cook.Inputs W) (g : Tapes.Present W Windows.archive)
    (hd : Num W.env D) (hc : Num W.env (fun x ↦ count (W.N x) (D x)))
    (hi : Num W.env I) (hl : ∀ x, I x < size (W.N x) (D x)) (variableSide ord wt : Bool) :
    format.view W (fun x ↦ stream variableSide ord wt (W.N x) (D x) (I x)) := by
  have hp := test h hd hi
  apply format.casesOnFlag hp.val
  · let Q := fun x ↦ valid (W.N x) (D x) (I x) = true
    let q : Subtype Q → α := Subtype.val
    have v := restrictWorld W Q
    have hj := visit h hd hi
    have hs := run (h.extend v) (g.extend v) (pairs:=fun y ↦ pair (W.N (q y)) (D (q y)) (I (q y)))
      (v.number hd) (v.number hc) (v.number hj.1) (v.number hj.2.1)
      (fun y ↦ mem (hl (q y)) y.property) variableSide ord wt
    refine format.eq (u:=fun y : Subtype Q ↦ sample (indexBits (W.N (q y)) (D (q y)))
      (term variableSide ord wt (W.N (q y)) (D (q y)) (pair (W.N (q y)) (D (q y)) (I (q y))))) hs ?_
    intro y
    rw [stream,ite_eq_left y.property]
  · refine format.eq (format.const _ 0) ?_
    intro y
    rw [stream,ite_eq_right y.property]

theorem addressNum (h : Cook.Inputs W) (hd : Num W.env D) (hi : Num W.env I)
    (variableSide : Bool) : Num W.env (fun x ↦ address variableSide (W.N x) (D x) (I x)) := by
  cases variableSide
  · exact Num.const 0
  · exact (visit h hd hi).2.2

def output (variableSide ord wt : Bool) (N d : ℕ) :=
  Bins.three (d+1) (size N d) (address variableSide N d) (stream variableSide ord wt N d)

theorem issue (h : Cook.Inputs W) (g : Tapes.Present W Windows.archive)
    (hd : Num W.env D) (hc : Num W.env (fun x ↦ count (W.N x) (D x))) (variableSide ord wt : Bool) :
    Issued W (fun x ↦ Bins.triplet.pack (output variableSide ord wt (W.N x) (D x)))
      (fun x ↦ Bins.fee (D x+1) (size (W.N x) (D x))) := by
  refine Bins.issue (stream:=fun x ↦ stream variableSide ord wt (W.N x) (D x))
    (addr:=fun x ↦ address variableSide (W.N x) (D x))
    (hd.add (Num.const 1)) (amount h hd) (fun _ _ h' ↦ within _ _ _ _ h') ?_
  intro β U q i v hi hl
  have hu := h.extend v
  have ha := addressNum hu (v.number hd) hi variableSide
  have hs := contribution hu (g.extend v) (v.number hd)
    ((v.number hc).eq (fun y ↦ by rw [v.size])) hi
    (fun y ↦ by rw [v.size]; exact hl y) variableSide ord wt
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at ha hs
  exact ⟨ha,hs⟩

end Scan
end Terms
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
