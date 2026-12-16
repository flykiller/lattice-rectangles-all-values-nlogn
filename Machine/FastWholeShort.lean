import FastWholeGate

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
namespace Whole
open Service.Choose
variable {r t : Bank w} {b D E : ℕ} {u : Fragment} {v : Code}
namespace Short
variable {n : ℕ}

def seq (L : ℕ) : ℕ → Code
  | 0 => .cpu (.op .sub 3 3 3)
  | i+1 => seq L i ⋆ₘ writeAt L i

def code (L : ℕ) := seq L L

theorem len (hi : i < k) : cell L i < (seq L k).len := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [seq,Code.len,writeLen]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|hl
    · subst k
      omega
    · have := ih hl
      omega

theorem seqRun (hw : 0 < w) (hs : (s 0).val = N) (hk : k ≤ L) (hl : L < 2^w)
    (hn : N ≤ m) (hm : m ≤ 2^w) (M : Mem w) :
    ∃ t T b, Run m (seq L k) s M t T b ∧ b ≤ (seq L k).len ∧
      t 0 = s 0 ∧ contains L N k T := by
  induction k with
  | zero =>
    rw [seq]
    exact ⟨_,_,_,.cpu (.op ..),le_rfl,rfl,fun _ h ↦ by omega⟩
  | succ k ih =>
    obtain ⟨r,R,b,hb,hr,he,hc⟩ := ih (by omega)
    obtain ⟨t,T,d,hd,ht,hg,hz⟩ := writeRun hw (congrArg Fin.val he |>.trans hs)
      (by omega : k < 2^w) hn hm hc
    rw [seq,Code.len]
    exact ⟨t,T,_,hb.seq hd,Nat.add_le_add hr ht,hg.trans he,hz⟩

theorem run (hw : 0 < w) (hs : (s 0).val = N) (h : N < L) (hl : L < 2^w)
    (hc : (code L).len < 2^w) (M : Mem w) :
    ∃ t T b, Run (N+1) (code L) s M t T b ∧ b ≤ (code L).len ∧ Reap.Exit.correct N T := by
  obtain ⟨r,R,b,hb,hr,_,hz⟩ := seqRun hw hs (le_refl L) hl (Nat.le_succ N) (by omega) M
  refine ⟨r,R,b,hb,hr,?_⟩
  intro i hi
  have hh := hi.trans h
  have hu : cell L i < 2^w := (len (L:=L) hh).trans hc
  rw [hz i hh hi,valNat hu,correct hh]

end Short
end Whole
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
