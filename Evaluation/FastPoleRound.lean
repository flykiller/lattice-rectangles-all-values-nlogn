import FastPoleGeometry

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Line.Fixed Level
open TransferWidth (Fr Scalar)
variable {L D N s c k : ℕ} {r : Row}

theorem poleDivide {z : VecZ} (hz : Bounded L z) (v : VecZ)
    {i t : ℕ} (hi : i ≤ 2^D) (ht : 0 < t) :
    Bounded (L+D) (Center.divideRound z v i t) := by
  let f := Series.ratioZ z v
  have hd : 0 ≤ f.den := add_nonneg (sq_nonneg v.1) (sq_nonneg v.2)
  have he : |v.1|+|v.2| ≤ f.den := add_le_add (absSquare _) (absSquare _)
  have hm (x y : ℤ) (hx : Scalar L x) (hy : Scalar L y) :
      |x*v.1|+|y*v.2| ≤ 2^L*f.den := by
    rw [abs_mul,abs_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2:ℤ)^L))
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hy (abs_nonneg _))
  have hr : |f.re| ≤ 2^L*f.den := (abs_add_le ..).trans (hm _ _ hz.1 hz.2)
  have hj : |f.im| ≤ 2^L*f.den := by
    change |z.2*v.1-z.1*v.2| ≤ _
    rw [sub_eq_add_neg]
    exact (abs_add_le ..).trans (by rw [abs_neg]; exact hm _ _ hz.2 hz.1)
  have ht' : 1 ≤ 4*(t:ℤ) := by omega
  have hd' := le_mul_of_one_le_left hd ht'
  have H (x : ℤ) (hx : |x| ≤ 2^L*f.den) :
      Scalar (L+D) (nearest (x*i) (4*(t:ℤ)*f.den)) := by
    apply roundWithin (hd.trans hd')
    rw [abs_mul,pow_add]
    refine le_trans (mul_le_mul hx (scalarNat hi) (abs_nonneg _) (by positivity)) ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left hd' (by positivity)
  exact ⟨H _ hr,H _ hj⟩

theorem poleNearest (hl : 32 ≤ L) (h : Geometry L N s r) (hk : k ≤ N.sqrt)
    (hc : c ≤ L) (p : Bool) (d : ℕ) :
    Bounded (43*L) (Center.nearestTerm (Center.prepare N (denominator N) c) N s
      (denominator N) r p d k) := by
  have hz := poleScale hl h.grid hc d
  rw [Center.nearestTerm,Center.compute]
  split
  · exact (poleDivide hz _ (poleIndex h hk) h.pos).up (by omega)
  · exact (poleDivide hz _ (Nat.one_le_two_pow (n:=0)) (by decide : 0 < 1)).up (by omega)

theorem poleTerm (hl : 32 ≤ L) (h : Geometry L N s r) (hr : r.last ≤ N.sqrt)
    (hc : c ≤ L) (p : Bool) (d : ℕ) (T : Series.Tables) :
    let v := (Center.fetch (Center.init N (denominator N) c) N s (denominator N) r p d T).data
    Fr (56*L) (Interp.exactZ c v.term).out := by
  let q := Series.request N s (denominator N) r
  have hk : q.atTerm ≤ N.sqrt := le_trans (b:=r.last) (min_le_left _ _) hr
  have hv := poleNearest hl h hk hc p d
  have hf := ratioBound (b:=c) hv (by decide : 0 < 1) (Nat.one_le_two_pow (n:=0)) (by omega)
  simp only [Center.fetch,Center.init,Center.setupEq,Center.termEq,Interp.exactZ]
  exact hf.up (by omega)
end Rectangles.Analysis.Digits.Fast.RegularCount
