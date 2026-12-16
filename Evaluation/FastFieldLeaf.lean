import FastFieldAudit
namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Level
open Interp (Ball)
open Regular (natZ)
open TransferWidth (Fr Scalar)
open Series (Fraction)
variable {L n k b l N s e i j : ℕ} {x y : Fraction} {z : VecZ} {v : Slice}

theorem intBound {a : ℤ} (ha : Scalar L a) : Fr L (Parts.integer a) := by
  have hh := (fitsNat (Nat.one_le_two_pow (n:=L))).frac
  exact ⟨ha,hh.im,hh.den,hh.pos⟩

theorem dyadicBound (hb : b ≤ L) (hz : Bounded L z) :
    Fr L (Parts.dyadic b z) :=
  ratioBound hz (by decide : 0 < 1) (Nat.one_le_two_pow (n:=0)) (by omega)

def blendAudit (hx : Fr L x) (hy : Fr L y) (hi : i ≤ L) (hj : j ≤ i) :
    Audit L (i+2) ⟨Parts.blendZ x y i j,0⟩ := by
  have hc := intBound ((scalarNat (Nat.choose_le_two_pow i j)).up hi)
  exact (((Audit.powQ hx j).timesQ (Audit.powQ hy (i-j))).timesQ
    (Audit.liftQ hc)).up (by omega)

def decodeAudit (hk : 0 < N.sqrt) (hu : N.sqrt ≤ 2^L) (hl : l ≤ N.sqrt)
    (hb : b ≤ L) (p : Bool) {z : Columns} (hz : Bounded L z.1 ∧ Bounded L z.2) :
    Audit L 3 ⟨Parts.decodeZ N l b p z,0⟩ := by
  have hx : Fr L (Interp.weight N p l).out := by
    cases p
    · exact (fitsNat (Nat.one_le_two_pow (n:=L))).frac
    · exact (rational (hl.trans hu) hu hk).frac
  have hy : Fr L (if p then (Interp.rational 1 N.sqrt).out else Parts.integer 0) := by
    split
    · exact (rational Nat.one_le_two_pow hu hk).frac
    · exact (fitsNat (Nat.zero_le (2^L))).frac
  exact ((Audit.liftQ hx).timesQ (Audit.liftQ (dyadicBound hb hz.1))).plusQ
    ((Audit.liftQ hy).timesQ (Audit.liftQ (dyadicBound hb hz.2)))

def leafCost (n : ℕ) := n*(n*(n+7)+1)

structure LeafData (L n N s e b : ℕ) (v : Slice) : Prop where
  count : n ≤ L
  bits : b ≤ L
  size : N.sqrt ≤ 2^L
  pos : 0 < N.sqrt
  hi : e ≤ N.sqrt
  x : Fr L (Parts.coords N s (floorBlock (Level.width N 2) e)).1
  y : Fr L (Parts.coords N s (floorBlock (Level.width N 2) e)).2
  slots : ∀ i < n, ∀ j ≤ i, Bounded L (item v i j).1 ∧ Bounded L (item v i j).2

def leafAudit (h : LeafData L n N s e b v) (p : Bool) :
    Audit L (leafCost n) ⟨Parts.leaf n N s e b p v,0⟩ := by
  have hl : floorBlock (Level.width N 2) e ≤ N.sqrt :=
    (Nat.div_mul_le_self (e-1) _).trans ((Nat.sub_le e 1).trans h.hi)
  unfold Parts.leaf
  refine Audit.sumQ (k:=n*(n+7)) n ?_
  intro i hi
  refine Audit.up (Audit.sumQ (k:=n+6) (i+1) ?_) (Nat.mul_le_mul_right _ hi)
  intro j hj
  have hxy := blendAudit h.x h.y (hi.le.trans h.count) (show j ≤ i by omega)
  have hz := decodeAudit h.pos h.size hl h.bits p (z:=item v i j) (h.slots i hi j (by omega))
  exact (hxy.timesQ hz).up (by omega)

theorem farBound (hg : denominator N ≤ 2^k) (hw : b + k*94 ≤ L) {x : Option SmallPart}
    (hx : ∀ z, x = some z → Bounded L z.value) :
    Fr L (Parts.far N b x) := by
  cases x with
  | none => exact (fitsNat (Nat.zero_le (2^L))).frac
  | some z =>
    have hh : (denominator N)^94 ≤ 2^(k*94) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hg _
    exact ratioBound (hx z rfl) (by unfold denominator; positivity) hh hw

#print axioms leafAudit
#print axioms farBound
end Rectangles.Analysis.Digits.Fast.RegularCount
