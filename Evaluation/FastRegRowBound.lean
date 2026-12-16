import FastRegCoefficients
import FastRegMoments

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Line.Fixed Level
open TransferWidth (Fr Scalar)
open CyclicRow.Width (Small)
open Regular (natZ)
open Interp (Ball)
open Series (Fraction)

variable {L n N s a b i j D : ℕ} {u : Vector VecZ n} {v : Fin n → VecZ}
  {z : VecZ} {r : Row} {q : Fraction × Fraction}

structure Geometry (L N s : ℕ) (r : Row) : Prop where
  room : 8 ≤ L
  grid : denominator N ≤ 2^L
  sample : s ≤ 2^L
  size : N.sqrt ≤ 2^L
  pos : 0 < N.sqrt
  prec : Nat.clog 2 (N+2) ≤ L
  start : r.start ≤ N.sqrt
  step : r.step ≤ N.sqrt
  base : Scalar (6*L) r.base
  delta : Scalar (6*L) r.delta

structure Tables (L n a b : ℕ) (z : VecZ) (v : Fin n → VecZ) (u : Vector VecZ n) : Prop where
  count : n ≤ L
  scale : Bounded L z
  samples : ∀ i, Bounded L (v i)
  roots : ∀ i : Fin n, Bounded L u[i]
  bits : a ≤ L
  sampleBits : b ≤ L

/-- Raw integer inputs to Regular.build after the common scale and roots have been evaluated. -/
def bank (n N a b : ℕ) (z : VecZ) (v : Fin n → VecZ) (u : Vector VecZ n) : Regular.Bank :=
  ⟨Transfer.ratio a 1 z, Array.ofFn (Regular.coefficient n N a b v u)⟩

theorem Geometry.radius (h : Geometry L N s r) : Short.radius N ≤ 2^L :=
  Nat.pow_le_pow_right (by decide) (by have := h.prec; omega)

theorem Geometry.raw (h : Geometry L N s r) (hi : i ≤ N.sqrt) {t : ℤ} (ht : Scalar (6*L) t) :
    Bounded (10*L) (Series.rawPhase N s (denominator N) i t) := by
  have hl := h.room
  have hd := scalarNat h.grid
  have hm : Scalar L (Short.modulus N) := by
    simpa only [Short.modulus,denominator,Nat.cast_pow,Nat.cast_ofNat] using hd
  have hi' := scalarNat (hi.trans h.size)
  have hc : Scalar (L+2) (2*(Nat.clog 2 (N+2):ℤ)+69) := by
    have hu := scalarNat (h.prec.trans Nat.lt_two_pow_self.le)
    have h2 : Scalar 1 2 := by unfold Scalar Small; decide
    have h69 : Scalar 7 69 := by unfold Scalar Small; decide
    exact ((h2.prod hu).sum (h69.up (by omega))).up (by omega)
  have hx := ((scalarNat h.sample).prod hi').up (show L+L ≤ 6*L+L by omega)
  have h9 : Scalar 4 9 := by unfold Scalar Small; decide
  constructor
  · simp only [Series.rawPhase, Scalar, Small, abs_neg]
    exact ((hi'.prod hc).prod hd).up (by omega)
  · exact (((hx.diff (ht.prod hd)).prod h9).prod hm).up (by omega)

theorem exactInput (h : Bounded L z) :
    Fits (L+1) (Interp.exactZ 0 z) :=
  ⟨ratioBound (h.up (Nat.le_succ L)) (by decide : 0 < 1)
    (Nat.one_le_two_pow (n:=0)) (by omega), h.mag⟩

theorem rational {k t : ℕ} (hk : k ≤ 2^L) (ht : t ≤ 2^L) (hp : 0 < t) :
    Fits L (Interp.rational k t) :=
  ⟨⟨scalarNat hk, (fitsNat hk).frac.im, scalarNat ht, by change 0 < (t:ℤ); exact_mod_cast hp⟩,hk⟩

theorem lower (n L : ℕ) : 11*L+3 ≤ inputWidth n L ∧ (n+2)*L ≤ inputWidth n L := by
  unfold inputWidth
  rw [Nat.add_mul n 16, Nat.add_mul n 2, Nat.mul_add n]
  omega

theorem ready (h : Geometry L N s r) (g : Tables L n a b z v u) (p : Bool) (d : ℕ) :
    let T := bank n N a b z v u
    Ready (inputWidth n L) n T.data (takePowers (makePowers N n) d n).data
      (Regular.phaseZ N s r.start r.base T) (Regular.phaseZ N s r.step r.delta T)
      (Interp.weight N p r.start) (Interp.slopeZ N p r) := by
  intro T
  have hl := h.room
  have hw := (lower n L).1
  have hs : Fits L ⟨T.scale,8⟩ := by
    have hh := g.bits
    exact ⟨ratioBound g.scale (by decide : 0 < 1) (Nat.one_le_two_pow (n:=0)) (by omega),
      Nat.le_trans (by decide : 8 ≤ 2^3) (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have he : L ≤ inputWidth n L := by omega
  constructor
  · exact (opFits .product hs (exactInput (h.raw h.start h.base))).up (by omega)
  · exact (opFits .product hs (exactInput (h.raw h.step h.delta))).up (by omega)
  · cases p
    · exact (fitsNat (Nat.one_le_two_pow (n:=L))).up he
    · exact (rational (h.start.trans h.size) h.size h.pos).up he
  · cases p
    · exact (fitsNat (Nat.zero_le (2^L))).up he
    · exact (rational (h.step.trans h.size) h.size h.pos).up he
  · intro k hk
    simp only [T, bank, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hk,
      Option.getD_some]
    exact coefficient g.count g.bits g.sampleBits h.radius g.samples g.roots ⟨k,hk⟩
  · intro k _
    exact (moments (n:=n) (by omega : 0 < L) h.size d k).trans
      (Nat.pow_le_pow_right (by decide) (lower n L).2)

theorem evaluateBound (h : Geometry L N s r) (g : Tables L n a b z v u) (p : Bool) (d : ℕ) :
    Fits (seriesWidth n (inputWidth n L)) (Regular.evaluate n N s p r
      (takePowers (makePowers N n) d n).data (bank n N a b z v u)) :=
  (seriesBound (ready h g p d)).2.2.2.2

theorem poleBound (w : Bool) (hq : Fr D q.1 ∧ Fr D q.2) : Fr D (Regular.pole w q) := by
  cases w
  · exact ⟨by simpa only [Regular.pole, Bool.false_eq_true, ite_false, Series.opposite,
                Scalar, Small, abs_neg] using hq.2.re,
           by simpa only [Regular.pole, Bool.false_eq_true, ite_false, Series.opposite,
                Scalar, Small, abs_neg] using hq.2.im, hq.2.den, hq.2.pos⟩
  · exact hq.1

theorem rowBound (h : Geometry L N s r) (g : Tables L n a b z v u) (w p : Bool) (d : ℕ)
    (hq : Fr D q.1 ∧ Fr D q.2) :
    Fr (D + seriesWidth n (inputWidth n L) + 1)
      (Regular.row n N s w p (bank n N a b z v u)
        (.row r (takePowers (makePowers N n) d n).data q)) :=
  (poleBound w hq).add (evaluateBound h g p d).frac

#print axioms ready
#print axioms rowBound
end Rectangles.Analysis.Digits.Fast.RegularCount
