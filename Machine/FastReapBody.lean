import FastReapTail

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
namespace Reap
open Ledger Ledger.Strand Safe
open Finset Rectangles.Sieve Rectangles.FastSieve Brush
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Exit
variable {r t : Bank w} {D b d j' : ℕ}

def step : Block := .one 4 ▷ .op .add 1 1 4 ▷ .op .add 2 2 4 ▷ .op .sub 0 0 4
def after (s : Bank w) := gate (gate (gate (set s 4 (wrap w 1))
  .add 1 1 4) .add 2 2 4) .sub 0 0 4
def body : Code := .read 5 1 ⋆ₘ .write 2 5 ⋆ₘ .cpu step
def copy : Code := loadAt 0 9 ⋆ₘ loadAt 1 20 ⋆ₘ .cpu (.op .sub 2 2 2) ⋆ₘ .loop 0 body

structure Registers (N i : ℕ) (s : Bank w) : Prop where
  left : s 0 = ((N-i:ℕ):Word w)
  source : s 1 = ((pos N+i:ℕ):Word w)
  target : s 2 = (i:Word w)

def copied (N i : ℕ) (T : Mem w) :=
  ∀ j < i, T j = (Answers.atIndex N j : Word w)

theorem stepSpec (s : Bank w) (z : Word w) : Does z step s (after s) 4 :=
  .seq (.one ..) (.seq (.op ..) (.seq (.op ..) (.op ..)))

theorem length : copy.len = 45 := by decide

theorem advance (h : Registers N i s) (hi : i < N) (v : Word w) :
    Registers N (i+1) (gate (after (set s 5 v)) .sub 3 3 3) := by
  constructor
  · change alu .sub (s 0) (wrap w 1) = _
    rw [h.left,subEq,wrapEq,← Nat.cast_sub (show 1 ≤ N-i by omega)]
    congr 1
  · change alu .add (s 1) (wrap w 1) = _
    rw [h.source,addEq,wrapEq,← Nat.cast_add,add_assoc]
  · change alu .add (s 2) (wrap w 1) = _
    rw [h.target,addEq,wrapEq,← Nat.cast_add]

theorem copyOne (h : Registers N i s) (hi : i < N) (hm : pos N+N ≤ m)
    (hw : m ≤ 2^w) (M : Mem w) :
    Run m body s M (after (set s 5 (M (pos N+i))))
      (Function.update M i (M (pos N+i))) 6 := by
  have ha : pos N+i < m := by omega
  have hb : (s 1).val = pos N+i := by rw [h.source,valNat (ha.trans_le hw)]
  have he := Run.read (m:=m) s M 5 1 (hb.trans_lt ha)
  rw [hb] at he
  let t := set s 5 (M (pos N+i))
  have hc : (t 2).val = i := by
    change (s 2).val = i
    rw [h.target,valNat (by omega : i < 2^w)]
  have hd := Run.write (m:=m) t M 2 5 (hc.trans_lt (by omega))
  rw [hc] at hd
  exact he.seq (hd.seq (.cpu (stepSpec t _)))

end Exit
end Reap
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
