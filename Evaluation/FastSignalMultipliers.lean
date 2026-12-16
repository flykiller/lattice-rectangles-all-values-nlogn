import FastSignalInput

namespace Rectangles.Analysis.Digits.Fast.Signal
open Line Line.Fixed Safe Finset Far
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

open Panel (Tracked)
variable {a b : Digits.Code} {P H g B m n t u : ℕ}

def multiplierCode (N : ℕ) (X Y W V : Digits.Code) (b : Bool) :=
  let A := geomAt (N/16) X
  if b then Digits.mul Y (Digits.add
    (Digits.mul W (Digits.add (Digits.mul (Digits.num N.sqrt) A) (momentAt (N/16) X)))
    (Digits.mul V A))
  else Digits.mul Y (Digits.mul W A)

def multiplierAt (N g : ℕ) (C : Panel.Cache) (s j : ℕ) : Bool → Digits.Code :=
  let u := Panel.calculate N g (Panel.work N g) (Panel.storedBits N g) C s j
  multiplierCode N (point N g C.bank s j) (point N g C.bank s (j*N.sqrt))
    (window N g u false) (window N g u true)

theorem powerLimit (hj : j ∈ indices N.sqrt) : j*N.sqrt ≤ 2*N := by
  apply (Nat.mul_le_mul_right _ (mem_Ico.mp hj).2.le).trans
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left 2 (Nat.sqrt_le _)

theorem kernels (hn : 2^32 ≤ N) (s : ℕ) (hj : 0 < j)
    (h : Stable (precision N) H 0 0 a (safePoint N s^j)) :
    Stable (precision N) H (precision N-4) (3*precision N-1) (geomAt (N/16) a) (geom (safePoint N s^j)) ∧
    Stable (precision N) H (2*precision N-8) (4*precision N-1) (momentAt (N/16) a) (moment (safePoint N s^j)) := by
  obtain ⟨hz,hi⟩ := pointInv (N := N) hn s hj
  have hp := largePrecision hn
  have inv := ((Stable.one (digitsLarge hn)).minus h).inverse hz hi (capBits hn)
  refine ⟨?_,?_⟩
  · rw [geom,div_eq_mul_inv]
    exact (h.product inv).relax (by omega) (by omega)
  · rw [moment,div_eq_mul_inv,← inv_pow,sq,← mul_assoc]
    exact ((h.product inv).product inv).relax (by omega) (by omega)

theorem computedMultipliers (hn : 2^32 ≤ N) (hj : j ∈ indices N.sqrt) (ha : active N s j)
    (g : ℕ) :
    let M := multiplierAt N g (Panel.prepare N g (Panel.storedBits N g)) s j
    Stable (precision N) (g*precision N) (precision N-4)
      (5*precision N-1) (M false) (dVal N (safePoint N s) j) ∧
    Stable (precision N) (g*precision N) (2*precision N-6)
      (8*precision N) (M true) (dDot N (safePoint N s) j) := by
  have hp := largePrecision hn
  have hx := pointStable hn (Panel.activeIndex hj) s g
  have hy := pointStable hn (powerLimit hj) s g
  rw [pow_mul] at hy
  obtain ⟨hA,hB⟩ := kernels hn s (mem_Ico.mp hj).1 hx
  have hw := windowStable hn hj ha g false
  have hv := windowStable hn hj ha g true
  have hk := Stable.num (H := g*precision N) (digitsLarge hn) (rootSize N)
  have hc : halfBits (precision N) ≤ precision N := by unfold halfBits; omega
  simp only [Bool.false_eq_true,ite_false,ite_true] at hw hv
  unfold halfBits at hc
  have hs : halfBits (precision N) ≤ precision N-4 := by unfold halfBits; omega
  rw [valFormula (by omega : 0 < N),dotFormula (by omega : 2 ≤ N) s (mem_Ico.mp hj).1]
  constructor
  · exact (hy.product (hw.product hA)).relax (by omega) (by omega)
  · exact (hy.product ((hw.product ((hk.product hA).plus hB)).plus (hv.product hA))).relax
      (by omega) (by omega)

end Rectangles.Analysis.Digits.Fast.Signal
