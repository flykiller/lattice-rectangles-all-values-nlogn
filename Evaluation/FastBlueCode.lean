import FastRadix
namespace Rectangles.Analysis.Digits.Fast.Blue
open Line Line.Fixed Poles
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {m n A B k : ℕ} {f g : ℕ → Code} {x y : ℕ → ℂ}

def scaleBound (m A B : ℕ) := (2^m*(A+1))*(2^m*(B+1))

def productCode (m A B : ℕ) (f g : ℕ → Code) (H : ℕ) : ℕ → Code :=
  let t := scaleBound m A B
  let G := H + margin m t + extra (2^m*(A+1)+2^m*(B+1)+1) + 2
  let a := shared m 1 A f G
  let b := shared m 1 B g G
  let c := shared m (2^m-1) t (fun i => mul (a i) (b i)) H
  fun k => divide (c k) (2^m)

def inputCode (n : ℕ) (f : ℕ → Code) (i : ℕ) :=
  if i < n then mul (f i) (phase (2*n) (i^2)) else num 0

def chirpCode (n j : ℕ) := phase (2*n) ((2*n-1)*(j^2+n^2))

def transformCode (n A : ℕ) (f : ℕ → Code) (H : ℕ) :=
  let c := productCode (level n) A 0 (inputCode n f) (chirpCode n) H
  fun k : ℕ => mul (phase (2*n) (k^2)) (c (n+k))

noncomputable section

theorem inversePower (hn : 0 < n) : root n ^ (n-1) = (root n)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ',Nat.sub_add_cancel hn,(primitiveRoot hn).pow_eq_one]

theorem stageGood (H : ℕ) (h : Signal (2^m) A f x) (hk : k < 2^m) :
    Good (shared m 1 A f H k) (Radix.dft m (root (2^m)) x k) := by
  simpa only [pow_one] using sharedGood 1 H h hk

theorem crossSignal (H : ℕ) (hx : Signal (2^m) A f x) (hy : Signal (2^m) B g y) :
    Signal (2^m) (scaleBound m A B)
      (fun i => mul (shared m 1 A f H i) (shared m 1 B g H i))
      (fun i => Radix.dft m (root (2^m)) x i * Radix.dft m (root (2^m)) y i) := by
  have he (i : ℕ) (hi : i < 2^m) := (stageGood H hx hi).product (stageGood H hy hi)
  refine ⟨he,fun i hi => ?_⟩
  exact (he i hi).bounded.trans (le_add_of_nonneg_right zero_le_one)

theorem productGood (H : ℕ) (hx : Signal (2^m) A f x) (hy : Signal (2^m) B g y)
    (hk : k < 2^m) :
    Good (productCode m A B f g H k) (product m (root (2^m)) x y k) := by
  let G := H + margin m (scaleBound m A B) + extra (2^m*(A+1)+2^m*(B+1)+1) + 2
  have hp : 0 < 2^m := by positivity
  have h := sharedGood (2^m-1) H (crossSignal G hx hy) hk
  rw [inversePower hp] at h
  rw [product,mul_comm,← div_eq_mul_inv]
  exact h.divideNat hp

theorem inputSignal (h : Signal n A f x) (hn : 0 < n) :
    Signal (2^level n) A (inputCode n f) (padded n (fun i => x i * root (2*n)^(i^2))) := by
  have hp : 0 < 2*n := by omega
  constructor
  · intro i _
    simp only [inputCode,padded]
    split
    · rename_i hi
      exact (h.good i hi).product (goodPhase hp _)
    · simpa using goodNum 0
  · intro i _
    simp only [padded]
    split
    · rename_i hi
      rw [norm_mul,norm_pow,(primitiveRoot hp).norm'_eq_one hp.ne',one_pow,mul_one]
      exact h.cap i hi
    · rw [norm_zero]; positivity

theorem chirpSignal (hn : 0 < n) :
    Signal (2^level n) 0 (chirpCode n) (fun j => (root (2*n)^(j^2+n^2))⁻¹) := by
  have hp : 0 < 2*n := by omega
  constructor
  · intro j _
    have h := goodPhase hp ((2*n-1)*(j^2+n^2))
    rw [pow_mul,inversePower hp,inv_pow] at h
    exact h
  · intro j _
    simp only [norm_inv,norm_pow,(primitiveRoot hp).norm'_eq_one hp.ne',one_pow,inv_one,
      Nat.cast_zero,zero_add,le_refl]

theorem codeGood (H : ℕ) (h : Signal n A f x) (hk : k < n) :
    Good (transformCode n A f H k)
      (∑ i ∈ Finset.range n, x i * ((root (2*n)^2)^k)^i) := by
  have hn : 0 < n := by omega
  have hp : 0 < 2*n := by omega
  have hnk : n+k < 2^level n := by have := (lengthBound hn).1; omega
  rw [← transformSpec (primitiveRoot hp).pow_eq_one hk]
  exact (goodPhase hp _).product (productGood H (inputSignal h hn) (chirpSignal hn) hnk)

end
end Rectangles.Analysis.Digits.Fast.Blue
