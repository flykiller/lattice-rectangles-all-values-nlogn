import FastRamPrecision
import FastRamOpen

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m b off a N i k : ℕ} {s : Bank w} {M : Mem w}

def tableSpace (N : ℕ) := 2*N+2
def setup : Code := .cpu findBits ⋆ₘ buildTable ⋆ₘ publish
def setupTicks (N : ℕ) := 5*precision N+7+(fillTicks (digitBits N)+5)

theorem tableRoom (hn : 2^32 ≤ N) (ha : 2 ≤ a) (he : w = a*precision N) :
    precision N < w ∧ N+2 < 2^w ∧
      Layout w (tableSpace N) (digitBits N) (N+2) := by
  have hc : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide) _
  have hp : 0 < precision N :=
    Nat.pos_of_ne_zero (by intro h; rw [h,pow_zero] at hc; omega)
  have hw : precision N < w := by rw [he]; nlinarith
  have hf : tableSpace N ≤ 2^w := by
    refine le_trans (b:=2^(precision N+1)) ?_ (Nat.pow_le_pow_right (by decide) hw)
    rw [pow_succ,tableSpace]
    omega
  have hh := sizes hn (by omega : 0 < a)
  refine ⟨hw,?_,⟨?_,hf,?_⟩⟩
  · unfold tableSpace at hf
    omega
  · rw [he]
    exact hh.2.1
  · unfold tableSpace
    have := hh.2.2.1
    omega

theorem setupSpec (hn : 2^32 ≤ N) (ha : 2 ≤ a) (he : w = a*precision N)
    (h0 : (s 0).val = N) (M : Mem w) :
    ∃ t T, Run (tableSpace N) setup s M t T (setupTicks N) ∧ (t 0).val = N ∧
      Registers N (digitBits N) t ∧ Saved (tableSpace N) N (digitBits N) T ∧
      ∀ i, i < N ∨ N+2+radix (digitBits N)*radix (digitBits N) ≤ i → T i = M i := by
  obtain ⟨hp,hu,hl⟩ := tableRoom hn ha he
  obtain ⟨r,hr,hb,ho⟩ := findBitsSpec h0 hu hp.le (M 0)
  obtain ⟨u,U,hf,ht,hx,hm,hd,he'⟩ := buildTableSpec hl hb ho M
  obtain ⟨hw,hs,hk,hh,hg⟩ := publishSpec (s:=u) ⟨hd,hm,he'⟩ ht
  refine ⟨_,_,.seq (.cpu hr) (.seq hf hw),hs,hk,hh,?_⟩
  intro i hi
  exact (hg i (by omega)).trans (hx i (by omega))

theorem setupCost (hn : 2^32 ≤ N) :
    setupTicks N + 1 ≤ 5*precision N + 18*N + 22 := by
  have hh := (sizes hn (by decide : 0 < 1)).2.2.1
  have ha := Nat.mul_le_mul_left (radix (digitBits N))
    (show 1 ≤ radix (digitBits N) from Nat.one_le_two_pow)
  rw [Nat.mul_one] at ha
  unfold setupTicks fillTicks
  omega

theorem setupLen : setup.len < 2^8 := by decide

theorem setupRuns (hn : 2^32 ≤ N) (ha : 2 ≤ a) (he : w = a*precision N) :
    Fits setup.program N w (tableSpace N) ∧
    ∃ (st : State w) (cost : ℕ), Runs setup.program (tableSpace N) (init w N) st (setupTicks N+1) cost ∧
      cost ≤ 6*w*(setupTicks N+1) ∧ (st.reg 0).val = N ∧
      Saved (tableSpace N) N (digitBits N) st.mem ∧
      ∀ i < N, st.mem i = wrap w 0 := by
  obtain ⟨hp,hu,hl⟩ := tableRoom hn ha he
  have hs : ((init w N).reg 0).val = N := valNat (by omega : N < 2^w)
  obtain ⟨t,T,hr,ht,_,hh,hx⟩ := setupSpec hn ha he hs (init w N).mem
  obtain ⟨b,hb,hc⟩ := hr.finish (by unfold tableSpace; omega) (by omega)
  refine ⟨Code.fits (by unfold tableSpace; omega) (by omega) hl.fits
    (setupLen.trans_le (by omega)),⟨setup.len,t,T⟩,b,hb,hc,ht,hh,?_⟩
  exact fun i hi ↦ hx i (Or.inl hi)

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
