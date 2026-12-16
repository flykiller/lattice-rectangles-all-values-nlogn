import FastLedgerTermsFactor
import FastScheduleCap
import FastExtraBound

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

def count (N d : ℕ) := (Sparse.support N.sqrt d).length
def indexBits (N d : ℕ) := Machine.magnitude N+Digits.extra (count N d)
def win (N a : ℕ) := Memo.window N (Memo.build N) a
def multiplier (wt : Bool) (p : Pair) :=
  if wt then Digits.num (p.1-p.2) else Digits.num 1
def term (variableSide ord wt : Bool) (N d : ℕ) (p : Pair) :=
  Machine.part (Memo.build N) N d ord wt (factor variableSide) p

def ask (B x y z : ℕ) := B+Digits.extra (x*y+z+1)+Digits.extra (x+y+1)

theorem largeDigits (hn : 2^32 ≤ N) : 33 ≤ precision N := by
  by_contra! h
  have he := (Nat.le_pow_clog (by decide : 1 < 2) (N+2)).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show precision N ≤ 32 by omega))
  omega

theorem countBound (N d : ℕ) : count N d ≤ 4*N.sqrt*(4*N.sqrt/d) := by
  unfold count Sparse.support
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans_eq (Sparse.countKeys ..)

theorem countCap (N d : ℕ) : Cap (count N d) ((precision N+3)+(precision N+3)) := by
  have h : Cap (4*N.sqrt) (precision N+3) :=
    Nat.le_trans (by omega : 4*N.sqrt ≤ 8*N.sqrt) (Machine.sizeCap N)
  have he : Cap (4*N.sqrt/d) (precision N+3) := Nat.le_trans (Nat.div_le_self _ _) h
  exact Nat.le_trans (countBound _ _) (h.times he)

theorem inside {x y z : ℕ} (hn : 2^32 ≤ N) (d : ℕ)
    (hx : Cap x (precision N+3)) (hy : Cap y (precision N+3)) (hz : Cap z (precision N+3)) :
    Memo.floorBits N ≤ ask (indexBits N d) x y z ∧
    ask (indexBits N d) x y z < Memo.floorBits N+Memo.count N := by
  have one : Cap 1 0 := by unfold Cap;decide
  have hc := (countCap N d).extraBound
  have hi := (((hx.times hy).plus hz).plus one).extraBound
  have hj := ((hx.plus hy).plus one).extraBound
  have hp := largeDigits hn
  rw [ask,indexBits,Machine.magnitude,Memo.count]
  omega

theorem pairBounds {p : Pair} (hp : p ∈ Sparse.support N.sqrt d') :
    0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ 2*N.sqrt-1 := by
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hp
  have hh := (List.mem_filter.mp hi).2
  simp only [Sparse.keep,decide_eq_true_eq,he] at hh
  exact ⟨hh.1,hh.2.1,hh.2.2.1⟩

theorem factorBound {p : Pair} (hp : p ∈ Sparse.support N.sqrt d') (variableSide ord wt : Bool) :
    Cap (factor variableSide ord wt d' p.1 (p.1+p.2)).bound (precision N+3) := by
  obtain ⟨_,hy,hx⟩ := pairBounds hp
  have hh := Machine.sizeCap N
  have h1 : 1 ≤ 2^(precision N+3) := Nat.one_le_two_pow
  unfold Cap
  cases variableSide
  · simp only [factor,Bool.false_eq_true,ite_false,Machine.constantPart,Digits.first,
      Digits.second,one_dvd,ite_true]
    split_ifs <;> simp only [Digits.divide,Digits.sub,Digits.add,Digits.mul,Digits.num,
      Digits.neg,Digits.inv,mul_one] <;> omega
  · simp only [factor,ite_true,Machine.variablePart]
    split_ifs <;> simp only [Digits.divide,Digits.mul,Digits.num,Digits.neg,Digits.inv,mul_one] <;> omega

theorem covered (hn : 2^32 ≤ N) {p : Pair} (hp : p ∈ Sparse.support N.sqrt d')
    (variableSide ord wt : Bool) :
    let b := ask (indexBits N d') (win N p.1).bound (multiplier wt p).bound
      (factor variableSide ord wt d' p.1 (p.1+p.2)).bound
    Memo.floorBits N ≤ b ∧ b < Memo.floorBits N+Memo.count N := by
  have hx := (pairBounds hp).2.2
  have hu := Machine.sizeCap N
  apply inside hn d' _ _ (factorBound hp variableSide ord wt)
  · exact Nat.le_trans (windowBound _ _) (by omega)
  · have h1 : 1 ≤ 2^(precision N+3) := Nat.one_le_two_pow
    unfold Cap multiplier
    split <;> simp only [Digits.num] <;> omega

end Terms
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
