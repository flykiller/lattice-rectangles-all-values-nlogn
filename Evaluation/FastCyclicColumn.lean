import FastCyclicRaw
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Width
open Line Line.Fixed Line.ZTransform
open Tensor (Cap capOne capTwo capFour)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N n i j a b k t d w B e f r m : ℕ} {u v : Code}

open Nodal (orders)

theorem rowScale (n N : ℕ) : Catalogue.rowWidth n N ≤ 5*scale n N := by
  have hh := scaleLo n N
  have he := clogCap (capTwo.times (show Cap n n from Nat.lt_two_pow_self.le))
  have hg : (1+Catalogue.scale N)*n ≤ scale n N := by
    rw [scale,mul_comm (n+1)]
    exact Nat.mul_le_mul (by unfold Catalogue.scale precision; omega) (by omega)
  unfold Catalogue.rowWidth
  change (1+Catalogue.scale N)*n+Nat.clog 2 (2*n)+(precision N+3)*2+1+precision N ≤ _
  omega

structure EncodeFits (w n N k : ℕ) (p : Bool) (z : Series.Fraction) : Prop where
  product : Products w (if p then k else 1,0) (z.re,z.im)
  re : let v := Parts.timesQ (Parts.integer (if p then k else 1)) z
       RoundRaw w (v.re*2^Catalogue.rowWidth n N) v.den
  im : let v := Parts.timesQ (Parts.integer (if p then k else 1)) z
       RoundRaw w (v.im*2^Catalogue.rowWidth n N) v.den
  output : VectorFits w (encodeAt n N k p z)

theorem encodeFits {z : Series.Fraction} (hz : fracFits (91*scale n N) z)
    (hk : k ≤ N.sqrt) (p : Bool) : EncodeFits (98*scale n N) n N k p z := by
  have hs := scaleLo n N
  have hb := rowScale n N
  let c : ℤ := if p then k else 1
  have hc : Small (precision N) c := by
    have hh : k ≤ 2^precision N := hk.trans ((Nat.sqrt_le_self N).trans (precisionBound N))
    unfold c Small
    split
    · rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hh
    · rw [abs_one]; exact one_le_pow₀ (by decide)
  have hv : VectorFits (precision N) (c,0) :=
    ⟨hc,show |(0:ℤ)| ≤ 2^precision N by rw [abs_zero]; positivity⟩
  have ht : VectorFits (91*scale n N) (z.re,z.im) := ⟨hz.2.2.1,hz.2.2.2⟩
  have hp := products hv ht (w:=precision N+91*scale n N+1) le_rfl
  let v := Parts.timesQ (Parts.integer c) z
  have hd : v.den = z.den := one_mul _
  have hpos : 0 < v.den := hd.symm ▸ hz.1
  have hu : Small (91*scale n N) v.den := by
    rw [Small,abs_of_pos hpos,hd]
    exact hz.2.1
  have hr := rounding (hp.result.1.prod (powSmall (Catalogue.rowWidth n N))) (hu.up (by omega))
    hpos (w:=98*scale n N) (by omega)
  have hi := rounding (hp.result.2.prod (powSmall (Catalogue.rowWidth n N))) (hu.up (by omega))
    hpos (w:=98*scale n N) (by omega)
  refine ⟨products hv ht (by omega),hr,hi,?_⟩
  have hcanon : Interp.canonical v = v := by
    rw [Interp.canonical,ite_eq_right hpos.ne',ite_eq_right (not_lt.mpr hpos.le)]
  change VectorFits _ (Catalogue.encodeQ _ v)
  rw [Catalogue.encodeQ,hcanon]
  exact ⟨hr.output,hi.output⟩

-- All actual prefix lengths, including the zero prefix.
theorem columnFits (hn : n = orders) (ha : a ≤ precision N)
    (hi : i ≤ 514*Short.radius N) (hj : j ≤ 514*Short.radius N)
    (hk : k ≤ N.sqrt) (hd : d = 1 ∨ d = 2) (p : Bool) (s : Fin orders) :
    fits (Words.rowSigned N) ((column n N a i j d hn p).getD k 0 s) ∧
    Words.rowSigned N ≤ 12*scale n N := by
  subst n
  rw [columnEq N a i j hd]
  refine ⟨Words.rowFits ha (Nat.lt_succ_of_le hi) (Nat.lt_succ_of_le hj)
    (by omega) hk p s,?_⟩
  have he := rowScale orders N
  rw [Catalogue.rowWidthEq] at he
  have hh := scaleLo orders N
  unfold Words.rowSigned
  omega

def coefficient (n : ℕ) := 700*(n+1)*33*(4*n+1)
theorem linear (n N : ℕ) : limit n N ≤ coefficient n * precision N := by
  have hp : 1 ≤ precision N := by
    have h := Nat.le_pow_clog (by decide : 1 < 2) (N+2)
    by_contra! h0
    have he : Nat.clog 2 (N+2) = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0)
    rw [he,pow_zero] at h
    omega
  calc
    _ ≤ 700*((n+1)*(33*precision N))*(4*n+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
    _ = _ := by unfold coefficient; ring

theorem uniform (hn : n = orders) (ha : a ≤ precision N)
    (hi : i ≤ 514*Short.radius N) (hj : j ≤ 514*Short.radius N)
    (hk : k ≤ N.sqrt) (hd : d = 1 ∨ d = 2) (p : Bool) (s : Fin n) :
    let z := sample n N a i j d k s.val
    limit n N ≤ coefficient orders * precision N ∧
    EntryFits n N (coord n N a i j k s.val) ∧ fracFits (91*scale n N) z ∧
    EncodeFits (98*scale n N) n N k p z ∧
    fits (Words.rowSigned N) ((column n N a i j d hn p).getD k 0 (Fin.cast hn s)) ∧
    Words.rowSigned N ≤ 12*scale n N := by
  have hpos : 0 < n := hn.symm ▸ Fixed.sizePos
  obtain ⟨hr,hv⟩ := sampleFits hpos ha hi hj hk d s.val
  exact ⟨by rw [hn]; exact linear _ _,hr,hv,encodeFits hv hk p,
    columnFits hn ha hi hj hk hd p (Fin.cast hn s)⟩

