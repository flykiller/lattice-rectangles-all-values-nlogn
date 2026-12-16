import FastLedgerWindowsBank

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
namespace Windows
open Strand
variable {b H I J : α → ℕ} {a' b' d' e' r l : ℕ}
open Cook.Weights WindowDigits

theorem countTerms (N a k : ℕ) :
    ((List.range k).map (fun i ↦ (if a ≤ N.sqrt+i then win N i else Digits.num 0).bound)).sum =
      k-(a-N.sqrt) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    by_cases h : a ≤ N.sqrt+k <;> simp [h,win,Digits.num] <;> omega

theorem bound (N a : ℕ) :
    (Memo.window N (Memo.build N) a).bound = N.sqrt-(a-N.sqrt) := by
  rw [Memo.windowEq]
  exact countTerms N a N.sqrt

theorem sumVec (f : ℕ → ℤ) (k : ℕ) :
    ((List.range k).map (fun i ↦ (f i,(0:ℤ)))).sum = (∑ i ∈ range k, f i, (0:ℤ)) := by
  induction k with
  | zero => simp; rfl
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]
    simp [Prod.mk_add_mk]

theorem sumEq (N b a : ℕ) : (windowSum N a).eval b =
    ZTransform.shrink (2^Digits.extra N.sqrt) (raw N (b+Digits.extra N.sqrt) a,0) := by
  simp only [windowSum,Digits.combine,List.length_range,raw,← sumVec]
  congr 2
  apply List.map_congr_left
  intro i _
  by_cases h : a ≤ N.sqrt+i <;> simp [piece,h,win,Digits.num]

theorem fetch (g : Tapes.Present W archive) (hi : Num W.env I) (ha : Num W.env J)
    (hl : ∀ x, I x < Memo.count (W.N x)) (ht : ∀ x, J x < Memo.width (W.N x)) :
    Z W.env (fun x ↦ raw (W.N x) (bits (W.N x) (I x)) (J x)) := by
  have a : Packed W pageCode (fun x ↦ page (W.N x) (bits (W.N x) (I x))) :=
    tabGet (E:=pageCode) (deflt:=page 0 0)
      (f:=fun x (i : Fin (Memo.count (W.N x))) ↦ page (W.N x) (bits (W.N x) i.val))
      g (fun x ↦ ⟨I x,hl x⟩) hi
  exact (tabGet (E:=Codec.signed) (deflt:=0)
    (f:=fun x (i : Fin (Memo.width (W.N x))) ↦ raw (W.N x) (bits (W.N x) (I x)) i.val)
    (Packed.split a).2 (fun x ↦ ⟨J x,ht x⟩) ha).view

theorem evaluate (h : Cook.Inputs W) (g : Tapes.Present W archive)
    (hb : Num W.env b) (ha : Num W.env J) (ht : ∀ x, J x < Memo.width (W.N x))
    (hl : ∀ x, Memo.floorBits (W.N x) ≤ b x ∧ b x < Memo.floorBits (W.N x)+Memo.count (W.N x)) :
    V W.env (fun x ↦ (Memo.window (W.N x) (Memo.build (W.N x)) (J x)).eval (b x)) := by
  have hr := fetch g (hb.sub (floor h).num) ha (fun x ↦ by have := hl x; omega) ht
  have hv : V W.env (fun x ↦ (raw (W.N x)
      (bits (W.N x) (b x-Memo.floorBits (W.N x))) (J x),0)) := ⟨hr,Z.const 0⟩
  apply (hv.shrink (UnitAt.guard h.root).unit.val).eq
  intro x
  rw [Memo.windowEq,sumEq,bits,Nat.add_sub_of_le (hl x).1]

end Windows
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
