import FastStorePlace

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World.Directory (save saveSpec)

def boot := prepareArithmetic ⋆ₘ save 0 9

theorem bootLen : boot.len < 2^9 := by
  rw [boot,Code.len,save,Code.len,Code.len,addressAtLen,Code.len]
  have h := prepareArithmeticLen
  omega

theorem bootSpec (hn : 2^32 ≤ N) (ha : 2 ≤ a) (he : w = a*precision N)
    (hm : divisionSpace N ≤ m) (hw : m ≤ 2^w) (h0 : (s 0).val = N) (M : Mem w) :
    ∃ t T b, Run m boot s M t T b ∧ b+1 ≤ 5*precision N+60*N+49 ∧
      Ready m N t T ∧ T 9 = (N:Word w) ∧
      ∀ i, (i < N ∧ i ≠ 9) ∨ divisionSpace N ≤ i → T i = M i := by
  obtain ⟨r,R,j,hr,hj,ht,hg,hs,hu,hl,hk⟩ := prepareArithmeticSpec hn ha he h0 M
  have hn' : 9 < N := by omega
  have hd : N ≤ divisionSpace N := by unfold divisionSpace; omega
  have hv := saveSpec r R 0 (hn'.trans_le (hd.trans hm)) hw
  have hb : ArithmeticTables m N (digitBits N) R :=
    World.Directory.keepSetup ⟨hs,hu,auxRoomOf hn ha he⟩ (fun _ _ ↦ rfl) hm hw
  refine ⟨_,_,_,(hr.extend hm).seq hv,by omega,?_,?_,?_⟩
  · exact ⟨⟨hg.shift,hg.mask,hg.base⟩,hb.below hn' _⟩
  · rw [Function.update_self]
    change r 0 = (N:Word w)
    rw [← ht,castVal]
  · intro i hi
    rw [Function.update_of_ne (by omega : i ≠ 9)]
    exact hi.elim (fun h ↦ hl i h.1) (hk i)
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
