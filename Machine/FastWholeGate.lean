import FastWholeLiteral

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

theorem testRun (hw : 0 < w) (hs : (s 0).val = N) (hi : i < 2^w) (m : ℕ) (M : Mem w) :
    ∃ t, Run m (testAt i) s M t M (i+3) ∧ t 0 = s 0 ∧
      (t 6).val = if i < N then 1 else 0 := by
  let t := gate (staged s (i:Word w)) .lt 6 4 0
  have ha : Run m (testAt i) s M t M (i+3) :=
    .cpu (.seq (i:=i+2) (j:=1) (Service.Choose.literal s (M 0) i) (.op ..))
  refine ⟨t,ha,rfl,?_⟩
  change (alu .lt (i:Word w) (s 0)).val = _
  rw [Scan.ltVal hw,valNat hi,hs]

def contains (L N i : ℕ) (M : Mem w) :=
  ∀ j < i, j < N → M j = (cell L j : Word w)

theorem writeRun (hw : 0 < w) (hs : (s 0).val = N) (hi : i < 2^w)
    (hn : N ≤ m) (hm : m ≤ 2^w) (hc : contains L N i M) :
    ∃ t T b, Run m (writeAt L i) s M t T b ∧ b ≤ (writeAt L i).len ∧
      t 0 = s 0 ∧ contains L N (i+1) T := by
  obtain ⟨r,hr,he,hb⟩ := testRun hw hs hi m M
  by_cases hl : i < N
  · rw [ite_eq_left hl] at hb
    obtain ⟨t,ht,hu⟩ := putRun (hl.trans_le hn) hm r M (cell L i)
    refine ⟨t,_,_,hr.seq (.take (by omega : (r 6).val ≠ 0) ht),?_,hu.trans he,?_⟩
    · rw [writeLen,putLen]
      omega
    · intro j hj hj'
      by_cases e : j = i
      · rw [e,Function.update_self]
      · rw [Function.update_of_ne e]
        exact hc j (by omega) hj'
  · rw [ite_eq_right hl] at hb
    refine ⟨r,M,_,hr.seq (.skip hb),?_,he,fun j _ hj ↦ hc j (by omega) hj⟩
    rw [writeLen]
    omega

end Short
end Whole
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
