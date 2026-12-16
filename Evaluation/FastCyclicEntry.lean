import FastCyclicScale
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Width
open Line Line.Fixed Line.ZTransform
open Tensor (Cap capOne capTwo capFour)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N n i j a b k t d w B e f r m : ℕ} {u v : Code}

variable {x : PairZ}

def fracFits (e : ℕ) (z : Series.Fraction) : Prop :=
  0 < z.den ∧ z.den ≤ 2^e ∧ |z.re| ≤ 2^e ∧ |z.im| ≤ 2^e

def sizeArg (n N : ℕ) (x : PairZ) := mul (num (factor n N ^ 2)) (mag x)
def places (n N d : ℕ) (x : PairZ) := bits n d (sizeArg n N x)

-- Certify all comparisons of a reciprocal, whether or not keep selects it.
structure InverseFits (n N d : ℕ) (x : PairZ) : Prop where
  scaleTest : BitsFits (limit n N) n d (sizeArg n N x) (90*scale n N)
  realTest : let b := places n N d x
             RoundFits (limit n N) n (mul x.1 (num (d*2^b))) (mag x) (16*2^b)
  imagTest : let b := places n N d x
             RoundFits (limit n N) n (mul (sub (num 0) x.2) (num (d*2^b))) (mag x) (16*2^b)
  output : fracFits (91*scale n N) (reciprocal n N d x)

theorem inverseFits (hx : Pair x (21*scale n N)) (hd : Cap d (21*scale n N)) :
    InverseFits n N d x := by
  have hs := scaleLo n N
  have hv : Budget (mag x) (44*scale n N) :=
    ((hx.re.times hx.re).plus (hx.im.times hx.im)).widen (by omega)
  have hc : Cap (factor n N ^ 2) (scale n N + scale n N) := by
    rw [pow_two]
    exact (factorCap n N).times (factorCap n N)
  have hu : Budget (sizeArg n N x) (90*scale n N) :=
    ((lit hc).times hv).widen (by omega)
  have hbits := bitsFits hu (hd.enlarge (show 21*scale n N ≤ 90*scale n N by omega))
    (limitLo (n:=n) (N:=N) (e:=4*(90*scale n N)+3) (by omega))
  let b := places n N d x
  have hb : b ≤ 90*scale n N+1 := hbits.result
  have hp := lit (hd.times (show Cap (2^b) b from le_rfl))
  have hz := lit (show Cap 0 0 from Nat.zero_le _)
  have hm : Cap (16*2^b) (230*scale n N) :=
    ((show Cap 16 4 by unfold Cap; decide).times
      (show Cap (2^b) b from le_rfl)).enlarge (by omega)
  have hh := limitLo (n:=n) (N:=N) (e:=2*(230*scale n N)+20) (by omega)
  have hr := roundFits ((hx.re.times hp).widen (f:=230*scale n N) (by omega))
    (hv.widen (by omega)) hm hh
  have hi := roundFits (((hz.minus hx.im).times hp).widen (f:=230*scale n N) (by omega))
    (hv.widen (by omega)) hm hh
  refine ⟨hbits,hr,hi,?_⟩
  have hbig : (16:ℤ)*2^b+1 ≤ 2^(91*scale n N) := by
    have h : Cap (16*2^b+1) (91*scale n N) :=
      (((show Cap 16 4 by unfold Cap; decide).times
        (show Cap (2^b) b from le_rfl)).plus capOne).enlarge (by omega)
    unfold Cap at h
    exact_mod_cast h
  have hm' : ((16*2^b:ℕ):ℤ)+1 ≤ 2^(91*scale n N) := by push_cast; exact hbig
  have hden : (2:ℤ)^b*↑(1:ℕ) ≤ 2^(91*scale n N) := by
    rw [Nat.cast_one,mul_one]
    exact pow_le_pow_right₀ (by decide) (by omega)
  exact ⟨show (0:ℤ) < 2^b*↑(1:ℕ) by positivity,hden,
    hr.result.trans hm',hi.result.trans hm'⟩

structure EntryFits (n N : ℕ) (x : PairZ) : Prop where
  cutoff : Sign (limit n N) n (sub (mul (num 16) (mag x)) (num (denom N ^ 2)))
  plain : InverseFits n N (denom N) x
  squared : InverseFits n N (denom N ^ 2) (square x)
  output : ∀ d, fracFits (91*scale n N) (item n N (denom N) d x)

theorem entryFits (hx : Pair x (5*scale n N)) : EntryFits n N x := by
  have hs := scaleLo n N
  have hd := denomCap N
  have hsq : Cap (denom N ^ 2) (8+precision N+(8+precision N)) := by
    rw [pow_two]
    exact hd.times hd
  have hr := inverseFits (n:=n) (N:=N) (hx.widen (by omega)) (hd.enlarge (by omega))
  have hi := inverseFits (n:=n) (N:=N) (hx.squared.widen (by omega)) (hsq.enlarge (by omega))
  refine ⟨?_,hr,hi,?_⟩
  · have hc := ((lit (show Cap 16 4 by unfold Cap; decide)).times hx.magCap).minus (lit hsq)
    exact sign (hc.widen (f:=50*scale n N) (by omega)) (limitLo (by omega))
  · intro d
    unfold item
    split
    · split
      · exact hr.output
      · exact hi.output
    · simp only [fracFits,Parts.integer,abs_zero]
      exact ⟨by decide,one_le_pow₀ (by decide),by positivity,by positivity⟩

theorem sampleFits (hn : 0 < n) (ha : a ≤ precision N)
    (hi : i ≤ 514*Short.radius N) (hj : j ≤ 514*Short.radius N) (hk : k ≤ N.sqrt)
    (d t : ℕ) :
    EntryFits n N (coord n N a i j k t) ∧
    fracFits (91*scale n N) (sample n N a i j d k t) := by
  have h := entryFits (coordCap hn ha hi hj hk t)
  exact ⟨h,h.output d⟩

