import FastStoreAsk
import FastDivisionPreprocess

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N i j k : ℕ} 

namespace Cells.World
open Line Line.Fixed RegularCount Tensor
variable {α β γ : Type} {d : Codec α} {e : Codec β} {v : α} {u : β}
variable {L R B C : ℕ}

namespace Directory
variable {w a m : ℕ} {M T : Mem w}

noncomputable def extent (N : ℕ) := divisionSpace N + (words N).length

theorem extentWidth : RegularCount.LogWidth extent := by
  obtain ⟨K,h⟩ := BSize.Family.uniform BSize.layout
  have hh : RegularCount.LogWidth (fun N ↦ (words N).length) :=
    ⟨K,fun N hn ↦ (h N hn).length⟩
  exact (((RegularCount.LogWidth.fixed 3).mul BSize.identity).add
    (RegularCount.LogWidth.fixed 2)).add hh

theorem keepSetup (h : ArithmeticTables (divisionSpace N) N (digitBits N) M)
    (hu : ∀ i < divisionSpace N, T i = M i) (hm : divisionSpace N ≤ m) (hw : m ≤ 2^w) :
    ArithmeticTables m N (digitBits N) T := by
  have hr := h.room.room
  refine ⟨h.products.extend hm hw hu,⟨?_,?_⟩,⟨hw,hr.trans hm⟩⟩
  · intro j hj
    rw [hu _ (by omega),h.extra.length j hj]
  · intro j hj hk
    change j < 2*radix (digitBits N) at hk
    exact (hu _ (by omega)).trans (h.extra.seed j hj hk)

theorem placed (h : ArithmeticTables (divisionSpace N) N (digitBits N) M)
    (hm : extent N ≤ m) (hw : m ≤ 2^w) :
    ∃ T : Mem w, Valid m N T ∧ ∀ i < divisionSpace N, T i = M i := by
  let T : Mem w := fun i ↦ if i < divisionSpace N then M i
    else (((words N)[i-divisionSpace N]?.getD 0 : ℤ) : Word w)
  have he : ∀ i < divisionSpace N, T i = M i :=
    fun i hi ↦ by simp only [T,ite_eq_left hi]
  unfold extent at hm
  refine ⟨T,⟨keepSetup h he (by omega) hw,?_⟩,he⟩
  intro i z hz
  have hi := (List.getElem?_eq_some_iff.mp hz).choose
  exact ⟨by omega,by simp [T,hz]⟩

end Directory
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
