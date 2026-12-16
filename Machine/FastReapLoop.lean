import FastReapBody
import FastReapPointer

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

theorem keep (ho : output N M) (hi : i < N) (z : Word w) : output N (Function.update M i z) := by
  intro j hj
  have hh := low N
  unfold divisionSpace at hh
  rw [Function.update_of_ne (by omega : pos N+j ≠ i)]
  exact ho j hj

theorem push (hc : copied N i M) (ho : output N M) (hi : i < N) :
    copied N (i+1) (Function.update M i (M (pos N+i))) := by
  intro j hj
  by_cases he : j = i
  · rw [he,Function.update_self]
    exact ho i hi
  · rw [Function.update_of_ne he]
    exact hc j (by omega)

theorem loop (hm : pos N+N ≤ m) (hw : m ≤ 2^w) (hn : N < m)
    (hi : i+b=N) (h : Registers N i s) (hc : copied N i M) (ho : output N M) :
    ∃ t T, Run m (.loop 0 body) s M t T (9*b+1) ∧ copied N N T := by
  induction b generalizing i s M with
  | zero =>
    have hh : (s 0).val = 0 := by
      rw [h.left,valNat (by omega : N-i < 2^w)]
      omega
    rw [mul_zero,zero_add]
    exact ⟨_,_,.stop hh,by rwa [show i=N by omega] at hc⟩
  | succ b ih =>
    have hl : i < N := by omega
    have hh : (s 0).val ≠ 0 := by
      rw [h.left,valNat (by omega : N-i < 2^w)]
      omega
    obtain ⟨t,T,ht,hg⟩ := ih (i:=i+1) (by omega) (advance h hl (M (pos N+i)))
      (push hc ho hl) (keep ho hl _)
    rw [show 9*(b+1)+1 = 6+3+(9*b+1) by omega]
    exact ⟨t,T,.more hh (copyOne h hl hm hw M) ht,hg⟩

theorem execute (h : Prepared N M) (hn : 2^32 ≤ N) (hm : pos N+N ≤ m) (hw : m ≤ 2^w)
    (s : Bank w) : ∃ t T, Run m copy s M t T (9*N+37) ∧ copied N N T := by
  have hp := low N
  unfold divisionSpace at hp
  have ha := loadAtSpec s M 0 (by omega : 9 < m) hw
  let r := set (scratch s 9) 0 (M 9)
  have hb := loadAtSpec r M 1 (by omega : 20 < m) hw
  let t := set (scratch r 20) 1 (M 20)
  have hc : Run m (.cpu (.op .sub 2 2 2)) t M (gate t .sub 2 2 2) M 1 :=
    .cpu (.op ..)
  have hg : Registers N 0 (gate t .sub 2 2 2) := by
    refine ⟨h.input,h.source,?_⟩
    change alu .sub (t 2) (t 2) = _
    rw [subEq,sub_self,Nat.cast_zero]
  obtain ⟨v,V,hd,hv⟩ := loop hm hw (by omega) (Nat.zero_add N) hg (fun _ hi ↦ by omega) h.block
  rw [show 9*N+37 = 9+3+(20+3+(1+(9*N+1))) by omega]
  exact ⟨v,V,ha.seq (hb.seq (hc.seq hd)),hv⟩

end Exit
end Reap
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
