import FastRamSetup
import FastRamFixedCost

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N a R : ℕ} {M : Mem w} {x y : ℤ}

def productQuery (a : ℕ) : Code := openHeader ⋆ₘ multiplyCode a

theorem queryLen (a : ℕ) : (productQuery a).len + 1 = ticks a + 7 := by
  rw [productQuery,Code.len,show openHeader.len = 7 by rfl,← ticksEq]
  omega

theorem queryFits (hn : 2^32 ≤ N) (ha : 2 ≤ a) (he : w = a*precision N) :
    Fits (productQuery a).program N w (tableSpace N) := by
  obtain ⟨_,hu,hl⟩ := tableRoom hn ha he
  refine Code.fits (by unfold tableSpace; omega) (by omega) hl.fits ?_
  rw [Nat.lt_iff_add_one_le,queryLen,he]
  have hp : 32 < precision N := by
    by_contra! h
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp h
    omega
  calc
    ticks a + 7 ≤ 2^9*(a+1)^3 := by
      unfold ticks
      ring_nf
      omega
    _ ≤ 2^9*(2^a)^3 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=a)) _)
    _ = 2^(9+a*3) := by rw [pow_add,pow_mul]
    _ ≤ 2^(a*precision N) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith only [ha,hp])

/-- The caller supplies only N and the operands. In particular the other registers
    may contain arbitrary data, and the same memory can serve subsequent calls. -/
def Handles (a N : ℕ) (M : Mem w) (x y : ℤ) := ∀ s : Bank w,
  (s 0).val = N → s 1 = (x:Word w) → s 2 = (y:Word w) →
  ∃ t c, Runs (productQuery a).program (tableSpace N) (⟨0,s,M⟩ : State w)
    ⟨(productQuery a).len,t,M⟩ (ticks a + 7) c ∧ c ≤ 6*w*(ticks a + 7) ∧ decode (t 2) = x*y

theorem handleProduct (hn : 2^32 ≤ N) (ha : 2 ≤ a) (he : w = a*precision N)
    (ht : Saved (tableSpace N) N (digitBits N) M)
    (hw : R+1 < w) (hxy : Width.Small R (x*y)) : Handles a N M x y := by
  obtain ⟨_,_,hl⟩ := tableRoom hn ha he
  have hk : w ≤ digitBits N*count a := by
    rw [he]
    exact (sizes hn (by omega : 0 < a)).2.2.2.1
  intro s h0 h1 h2
  obtain ⟨u,ho,hs⟩ := openHeaderSpec ht h0 hl.shift
  rw [h1,h2] at hs
  obtain ⟨t,hr,hv,_⟩ := signedProduct ht.table hs hk hw hxy
  have h : Run (tableSpace N) (productQuery a) s M t M (productQuery a).len := .seq ho hr
  obtain ⟨c,hc,hcost⟩ := h.finish (by unfold tableSpace; omega) (by omega)
  rw [queryLen] at hc hcost
  exact ⟨t,c,hc,hcost,hv⟩

theorem productService (hn : 2^32 ≤ N) (ha : 2 ≤ a) (he : w = a*precision N) :
    Fits setup.program N w (tableSpace N) ∧
    Fits (productQuery a).program N w (tableSpace N) ∧
    tableSpace N+9 = 2*N+11 ∧
    ∃ (st : State w) (cost : ℕ),
      Runs setup.program (tableSpace N) (init w N) st (setupTicks N+1) cost ∧
      setupTicks N+1 ≤ 5*precision N + 18*N + 22 ∧
      cost ≤ 6*w*(setupTicks N+1) ∧
      (∀ i < N, st.mem i = wrap w 0) ∧
      ∀ (R : ℕ) (x y : ℤ), R+1 < w → Width.Small R (x*y) → Handles a N st.mem x y := by
  obtain ⟨hf,st,c,hr,hc,_,ht,hz⟩ := setupRuns hn ha he
  exact ⟨hf,queryFits hn ha he,rfl,st,c,hr,setupCost hn,hc,hz,
    fun _ _ _ hw hxy ↦ handleProduct hn ha he ht hw hxy⟩

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
