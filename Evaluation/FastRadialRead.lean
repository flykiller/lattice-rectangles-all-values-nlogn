import FastRadialKernel
namespace Rectangles.Analysis.Digits.Fast.Radial
open Line Line.Fixed Safe Far Level Single
open CyclicRow.Width (Small VectorFits RoundRaw Products ShrinkFits shrinkFits products powSmall rounding)
open TransferWidth (Fr)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b i c k m j a H R W n L d e q B : ℕ} {w p : Bool} {v u : VecZ}

def Kernels (L H q b : ℕ) (v : VecZ) :=
  let f := frozen H v
  let g := inv q (minusOne H v)
  let t := extra (1*q+q+1)
  let h := extra (1+q+1)
  (∀ j ≤ t, Shift L H v (b+j+h) ∧ Inverse L H q v (b+j+h) ∧
     Multiply (4*L+16) (b+j) f g) ∧
  Inverse L H q v (b+t) ∧ Multiply (7*L+32) b (mul f g) g

theorem kernels {y : ℂ} (hv : VectorFits L v) (hh : H ≤ L)
    (hb : b + extra (1*q+q+1) + extra (1+q+1) + extra (2*q*q) + 3 + 2 ≤ H)
    (hg : ∃ f : Code, Good f y) (hy : ‖unpack H v-y‖ ≤ stepSize H)
    (hx : 1-y ≠ 0) (hc : ‖(1-y)⁻¹‖ ≤ (q:ℝ)) : Kernels L H q b v := by
  unfold Kernels
  intro f g t h
  have he : b+t+h+extra (2*q*q)+3+2 ≤ H := hb
  have run (j : ℕ) (hj : j ≤ t) :
      Shift L H v (b+j+h) ∧ Inverse L H q v (b+j+h) ∧ Multiply (4*L+16) (b+j) f g := by
    have hu := shift hv hh (b+j+h)
    have hz := inverse (q:=q) (B:=b+j+h) hv hh (by omega) hg hy hx hc
    exact ⟨hu,hz,multiply (B:=b+j) (f:=f) (g:=g) (t:=h) rfl hu.2 hz.2.2.2.2 (by omega) (by omega)⟩
  have hz := inverse (q:=q) (B:=b+t) hv hh (by omega) hg hy hx hc
  exact ⟨run,hz,multiply (B:=b) (f:=mul f g) (g:=g) (t:=t) rfl
    (run t le_rfl).2.2.2.2 hz.2.2.2.2 (by omega) (by omega)⟩

theorem result (h : Kernels L H q b v) (w : Bool) :
    VectorFits (7*L+34) ((if w then momentAt q (frozen H v) else geomAt q (frozen H v)).eval b) := by
  cases w
  · have hh := (h.1 0 (Nat.zero_le _)).2.2.2.2
    exact ⟨hh.1.up (by omega),hh.2.up (by omega)⟩
  · exact h.2.2.2.2

def QueryOK (N L s b i : ℕ) (T : Single.Bank) :=
  let H := needed N b
  let v := readPoint N s H i T
  VectorFits L v ∧ (0 < i → Kernels L H (2*N) b v) ∧
    ∀ w p, Fr (8*L+35) (term N s N.sqrt (coeffBits N+7) i w p T)

def bitsAt (N : ℕ) := Single.bits N.sqrt (coeffBits N+7)
def points (N : ℕ) := Radial.build N N.sqrt (needed N (bitsAt N))

theorem queryOK (hn : 2^32 ≤ N) (s : ℕ) (hi : i ≤ N.sqrt) :
    QueryOK N (256*precision N+3) s (bitsAt N) i (points N) := by
  let L := 256*precision N+3
  let b := bitsAt N
  let H := needed N b
  let v := readPoint N s H i (points N)
  have he : v = (Radial.exactPoint N s i).eval H := by
    unfold v points
    rw [buildEq hn]
    exact Radial.readEq N s H hi
  have hg := Radial.pointValid (by omega : 2 ≤ N) s i
  have hp := RootBank.limit hn
  have ht : H+extra 3+extra 3 ≤ 256*precision N := hp
  have ho := CyclicRow.Width.outOf hg
    (show Tensor.Cap (Radial.exactPoint N s i).bound 0 from Tensor.capOne)
    (w:=256*precision N) (B:=H) (by omega)
  have hv : VectorFits L v := he.symm ▸ CyclicRow.Width.vector ho.2.2 le_rfl
  have hh : H ≤ L := by unfold L; omega
  have hb : b ≤ L := by unfold H needed at hh; dsimp only at hh; omega
  have hk (hj : 0 < i) : Kernels L H (2*N) b v := by
    obtain ⟨heq,hu⟩ := Digits.pointNorm (by omega : 2 ≤ N) s
    have hlt := heq.trans_lt hu
    have hpow := pow_lt_one₀ (norm_nonneg _) hlt hj.ne'
    have hnorm : ‖safePoint N s^i‖ < 1 := by rwa [norm_pow]
    have hx : 1-safePoint N s^i ≠ 0 := sub_ne_zero.mpr (by
      intro hf; rw [← hf,norm_one] at hnorm; exact hnorm.false)
    have hc : ‖(1-safePoint N s^i)⁻¹‖ ≤ ((2*N:ℕ):ℝ) := by
      have hr : 1-boosted N^i ≤ ‖1-safePoint N s^i‖ := by
        simpa only [norm_one,norm_pow,heq] using norm_sub_norm_le (1:ℂ) (safePoint N s^i)
      rw [norm_inv,Nat.cast_mul,Nat.cast_ofNat]
      rw [heq] at hpow
      exact (inv_anti₀ (sub_pos.mpr hpow) hr).trans (capSize (by omega) hj).2
    exact kernels hv hh le_rfl ⟨_,hg⟩ (by rw [he]; exact hg.accurate _) hx hc
  refine ⟨hv,hk,?_⟩
  intro w p
  have hq : VectorFits (7*L+34) (Single.query N s b i w (points N)) := by
    rw [Single.query]; split
    · exact ⟨TransferWidth.zero _,TransferWidth.zero _⟩
    · exact result (hk (by omega)) w
  have hs : Tensor.Cap N.sqrt L := (Nat.sqrt_le_self N).trans
    ((precisionBound N).trans (Nat.pow_le_pow_right (by decide) (by unfold L; omega)))
  have hw : Fr L (Interp.weight N p i).out := by
    rw [Interp.weight]; split
    · exact ⟨TransferWidth.smallNat (hi.trans hs),TransferWidth.zero _,TransferWidth.smallNat hs,
        by change 0 < (N.sqrt:ℤ); exact_mod_cast Nat.sqrt_pos.mpr (by omega : 0 < N)⟩
    · simpa only [Interp.rational,Nat.cast_one] using! TransferWidth.intFr (TransferWidth.one L)
  have hz := TransferWidth.dyadic (b:=b) hq (by omega)
  exact (hw.mul hz).up (by unfold L; omega)
