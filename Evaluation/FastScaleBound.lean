import FastSeedBound

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Line.Fixed Line.ZTransform Level
open TransferWidth (Scalar)
variable {L N g : ℕ}

theorem extraBound (hg : g ≤ 2^L) : extra g ≤ L+3 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  have := Nat.one_le_two_pow (n:=L)
  rw [pow_add]
  omega

theorem centerBase (hg : g ≤ 2^L) (a : ℕ) :
    Bounded (4*L+3*a+20) ((Center.base g).eval a) := by
  let k := extra (g+1+1)
  have hk : k ≤ L+5 := by
    have := Nat.one_le_two_pow (n:=L)
    exact extraBound (L:=L+2) (by rw [pow_add]; omega)
  have hn : Bounded (L+(a+k)) ((num g).eval (a+k)) :=
    ⟨(scalarNat hg).prod (scalarPowTwo _),scalarZero _⟩
  let w := Digits.mul (num 2) Series.piCode
  have h := codeProductAt (v:=num g) (w:=Digits.inv 1 w) (a:=a) (g:=k) rfl hn
    (invWidth w (a+k))
  exact h.up (by omega)

theorem centerScale (hg : g ≤ 2^L) (B : ℕ) :
    Bounded (7*L+3*B+35) (Center.twice (Center.base g) B).first := by
  let k := extra (g*1+g*1+1)
  have hk : k ≤ L+5 := by
    have := Nat.one_le_two_pow (n:=L)
    exact extraBound (L:=L+2) (by rw [pow_add]; omega)
  have hv := centerBase hg (B+k)
  exact (shrinkWithin hv (by positivity : 0 < (2:ℤ)^k)).up (by omega)

theorem scaleInput (hm : denominator N ≤ 2^L) (a : ℕ) :
    Fits (14*L+3*a+69) (Interp.scaleBall N (denominator N) a 1
      (Center.prepare N (denominator N) a)) := by
  have hs : Center.size N (denominator N) ≤ 2^(4+L+L) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by decide : 9 ≤ 2^4) hm) hm
  constructor
  · have hb := centerScale hs (a+2)
    exact ratioBound (b:=a+2) (hb.up (by omega)) (by decide : 0 < 1)
      (Nat.one_le_two_pow (n:=0)) (by omega)
  · change (Center.size N (denominator N)*1)^1+1 ≤ _
    rw [mul_one,pow_one]
    have := Nat.one_le_two_pow (n:=4+L+L)
    exact le_trans (b:=2^(4+L+L+1)) (by rw [pow_succ]; omega)
      (Nat.pow_le_pow_right (by decide) (by omega))

#print axioms scaleInput
end Rectangles.Analysis.Digits.Fast.RegularCount
