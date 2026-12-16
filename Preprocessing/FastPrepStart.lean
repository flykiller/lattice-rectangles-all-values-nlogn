import FastPrepBoot

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

def Blank (N : ℕ) (T : Mem w) : Prop :=
  T 9 = (N:Word w) ∧ ∀ i, (i < N ∧ i ≠ 9) ∨ divisionSpace N ≤ i → T i = wrap w 0

def ticks (N : ℕ) := 5*precision N+60*N+49

theorem tickBound (N : ℕ) : ticks N ≤ 114*(N+1)*precision N := by
  have hp := precisionPos N
  have he := Nat.le_mul_of_pos_right N hp
  unfold ticks
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
  omega

theorem bitBound {b : ℕ} (he : w = a*precision N) (hb : b ≤ 6*w*k)
    (hk : k ≤ c*(N+1)*precision N) : b ≤ 6*a*c*(N+1)*precision N^2 := by
  exact hb.trans ((Nat.mul_le_mul_left _ hk).trans_eq (by rw [he]; ring))

theorem start (hn : 2^32 ≤ N) (ha : 2 ≤ a) (he : w = a*precision N)
    (hm : divisionSpace N ≤ m) (hw : m ≤ 2^w) :
    ∃ t T b, Run m boot (init w N).reg (init w N).mem t T b ∧ b+1 ≤ ticks N ∧
      Ready m N t T ∧ Blank N T := by
  have h0 : ((init w N).reg 0).val = N :=
    valNat (by unfold divisionSpace at hm; omega : N < 2^w)
  exact bootSpec hn ha he hm hw h0 (init w N).mem

theorem started (hn : 2^32 ≤ N) (ha : 2 ≤ a) (he : w = a*precision N)
    (hm : divisionSpace N ≤ m) (hw : m ≤ 2^w) :
    Fits boot.program N w m ∧
    ∃ (st : State w) (j b : ℕ), Runs boot.program m (init w N) st j b ∧
      j ≤ ticks N ∧ b ≤ 6*a*114*(N+1)*precision N^2 ∧
      Ready m N st.reg st.mem ∧ Blank N st.mem := by
  obtain ⟨t,T,k,hk,hb,hr,ht⟩ := start hn ha he hm hw
  have hx := (tableRoom hn ha he).1
  unfold divisionSpace at hm
  obtain ⟨b,he',hh⟩ := hk.finish (by omega) (by omega)
  refine ⟨Code.fits (by omega) (by omega) hw (bootLen.trans_le (by omega)),?_⟩
  exact ⟨_,_,_,he',hb,bitBound he hh (hb.trans (tickBound _)),hr,ht⟩
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
