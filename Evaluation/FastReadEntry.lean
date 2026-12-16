import FastReadSave

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.World
open Line
variable {α β : Type} {W : World α} {x : α}
variable {f g : α → ℤ} {n p : α → ℕ}

namespace Directory
variable {D : ℕ}

structure Valid (m N : ℕ) (M : Mem w) : Prop where
  tables : ArithmeticTables m N (digitBits N) M
  image : Stored m N M

theorem Valid.room (h : Valid m N M) : N < m :=
  lt_of_lt_of_le (by omega) h.tables.products.table.room

def entry := saveRequest ⋆ₘ openHeader

theorem entryLen : entry.len = 62 := by decide

def initial (st : State w) (x : Args D) :=
  (T06.request st x.N x.s x.l x.r).reg

theorem input (st : State w) (x : Args D) (h : Valid m x.N st.mem) :
    Input x m (arguments (initial st x) st.mem) := by
  have hn := x.large
  have hk := h.room
  refine ⟨by omega,?_,?_,?_,?_,h.image.keep (fun i hi ↦ argumentsKeep _ _ (by omega))⟩
  · rw [arguments,Function.update_of_ne (by decide : 9 ≠ (12:ℕ)),
      Function.update_of_ne (by decide : 9 ≠ (11:ℕ)),
      Function.update_of_ne (by decide : 9 ≠ (10:ℕ)),Function.update_self]
    rfl
  · rw [arguments,Function.update_of_ne (by decide : 10 ≠ (12:ℕ)),
      Function.update_of_ne (by decide : 10 ≠ (11:ℕ)),Function.update_self]
    rfl
  · rw [arguments,Function.update_of_ne (by decide : 11 ≠ (12:ℕ)),Function.update_self]
    rfl
  · rw [arguments,Function.update_self]
    rfl

theorem entrySpec (st : State w) (x : Args D) (h : Valid m x.N st.mem)
    (g : Size x.N w a c) :
    ∃ t T, Run m entry (initial st x) st.mem t T 62 ∧ Ready m x.N t T ∧
      Input x m T ∧ ∀ i ≥ x.N, T i = st.mem i := by
  have hn := x.large
  have hk := h.room
  have hw := h.tables.room.fits
  obtain ⟨r,hr,he⟩ := saveRequestSpec (initial st x) st.mem (by omega : 13 ≤ m) hw
  have h₀ : (r 0).val = x.N := by
    rw [he]
    change (x.N:Word w).val = x.N
    exact valNat (hk.trans_le hw)
  have ht : ∀ i ≥ x.N, arguments (initial st x) st.mem i = st.mem i :=
    fun i hi ↦ argumentsKeep _ _ (by omega)
  have hu := h.tables.above ht
  obtain ⟨t,hg,hp⟩ := openHeaderSpec hu.products h₀ g.digits.1
  exact ⟨_,_,hr.seq hg,⟨⟨hp.shift,hp.mask,hp.base⟩,hu⟩,input st x h,ht⟩

end Directory
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
