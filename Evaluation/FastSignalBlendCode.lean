import FastSignalFraction

namespace Rectangles.Analysis.Digits.Fast.Signal
open Line Line.Fixed Safe Finset Far
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

open Panel (Tracked)
variable {a b : Digits.Code} {P H g B m n t u : ℕ}

def blendCode (K j : ℕ) (D : Bool → Digits.Code) (X Y : Pairing Digits.Code) (w : Bool) :=
  let k := Digits.num K
  let i := Digits.num j
  if w then
    Digits.add
      (Digits.mul (D true) (Digits.sub (Digits.mul i (X false false))
        (Digits.mul k (X false true))))
      (Digits.mul (D false) (Digits.add (Digits.sub
        (Digits.sub (Digits.mul i (Y true false)) (Digits.mul (Digits.num (2*K)) (Y true true)))
        (Digits.mul i (X true false))) (Digits.mul k (X true true))))
  else
    Digits.mul (D false) (Digits.sub
      (Digits.sub (X false false) (Digits.num (Cached.rightSize K j))) (Y false false))

/-- Multiplication by i on a dyadic pair is an exact signed permutation. -/
def quarterTurn (a : Digits.Code) : Digits.Code :=
  ⟨a.bound,fun i => let z := a.eval i; (-z.2,z.1)⟩

def joinChannels (a b : Digits.Code) := Digits.add a (quarterTurn b)

theorem Stable.quarter (h : Stable P H n t a x) :
    Stable P H n t (quarterTurn a) (x*Complex.I) := by
  refine ⟨h.width,h.size,?_⟩
  intro i hi
  have ha := h.tracked _ hi
  refine ⟨by rw [norm_mul,Complex.norm_I,mul_one]; exact ha.bounded,?_⟩
  intro j hj
  have he : unpack j ((quarterTurn a).eval j) = unpack j (a.eval j) * Complex.I := by
    apply Complex.ext <;> simp [quarterTurn,unpack,neg_div]
  rw [he,← sub_mul,norm_mul,Complex.norm_I,mul_one]
  exact ha.accurate j hj

theorem blendStable (hn : 2^32 ≤ N) (hj : j ∈ indices N.sqrt)
    {D : Bool → Digits.Code} {X Y : Pairing Digits.Code} {A B : Pairing ℂ}
    (hu : Stable (precision N) H (precision N-4)
      (5*precision N-1) (D false) x)
    (hv : Stable (precision N) H (2*precision N-6)
      (8*precision N) (D true) y)
    (hx : ∀ a b, Stable (precision N) H (2*precision N-6) 0 (X a b) (A a b))
    (hy : ∀ a b, Stable (precision N) H (2*precision N-6) 0 (Y a b) (B a b)) :
    let V := blendCode N.sqrt j D X Y
    Stable (precision N) H (5*precision N-1) (10*precision N+halfBits (precision N)+3)
      (V false) (blend N.sqrt j x y false A B) ∧
    Stable (precision N) H (5*precision N-1) (10*precision N+halfBits (precision N)+3)
      (V true) (blend N.sqrt j x y true A B) := by
  have hp := digitsLarge hn
  have hp' := largePrecision hn
  have hs := rootSize N
  have hk := Stable.num (H := H) hp hs
  have hi := Stable.num (H := H) hp ((mem_Ico.mp hj).2.le.trans (twiceRoot N))
  have hd := Stable.num (H := H) hp (twiceRoot N)
  have hc : Cached.rightSize N.sqrt j ≤ N.sqrt := by
    have := rightLimit hj
    unfold Cached.rightSize
    omega
  have hr := Stable.num (H := H) hp (hc.trans hs)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hd
  simp only [blend,Bool.false_eq_true,ite_true,ite_false,← Cached.rightSizeEq]
  have hw : 2*halfBits (precision N) ≤ precision N+1 := by unfold halfBits; omega
  constructor
  · exact (hu.product (((hx false false).minus hr).minus (hy false false))).relax (by omega) (by omega)
  · have hl := hv.product ((hi.product (hx false false)).minus (hk.product (hx false true)))
    have hh := hu.product ((((hi.product (hy true false)).minus (hd.product (hy true true))).minus
        (hi.product (hx true false))).plus (hk.product (hx true true)))
    exact (hl.plus hh).relax (by omega) (by omega)

theorem packedStable (h : Stable P H (5*P-1) (10*P+halfBits P+3) a x)
    (q : Stable P H (5*P-1) (10*P+halfBits P+3) b y) :
    Stable P H (5*P) (10*P+halfBits P+6) (joinChannels a b) (pack x y) := by
  have := h.width
  exact (h.plus q.quarter).relax (by omega) (by omega)

end Rectangles.Analysis.Digits.Fast.Signal
