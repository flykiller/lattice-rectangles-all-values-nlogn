import FastSampleBound

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Level
variable {N s n a A d D : ℕ}

def sourceFactor (m n q d D : ℕ) :=
  fixedFactor m n q + (14+2*n+Nat.clog 2 n) + (6*d+84) + (6*D+84) + (28+3*D+69)

def nodeSamples (n N : ℕ) (w : Bool) : Fin n → VecZ :=
  fun i => RegData.sample n N w i.val

def inverseScale (N A : ℕ) :=
  Interp.scaleBall N (denominator N) A 1 (Center.prepare N (denominator N) A)

theorem fieldsBuilt (n N A b : ℕ) (v : Fin n → VecZ) :
    fieldBank n N A b ((Regular.common N).eval A) v (Interp.roots n A) (inverseScale N A) =
      Fields.build n N A b v := rfl

/-- Only the two adaptive precisions still need bounds. All other fields use
    their defining formula or the integer evaluator directly. -/
theorem packetBuilt (hN : 2^32 ≤ N) (hs : s < grid N) (hn : 0 < n)
    (ha : a ≤ d*precision N) (hA : A ≤ D*precision N) (m q : ℕ) (w : Bool) :
    let L := sourceFactor m n q d D * precision N
    PacketSource L n q N s (coeffBits N+2) (Catalogue.leafWidth m n N)
      (Catalogue.width n q N) a A (Catalogue.sampleWidth n N)
      ((Regular.common N).eval a) ((Regular.common N).eval A)
      (nodeSamples n N w) (Interp.roots n a) (Interp.roots n A) (inverseScale N A) := by
  intro L
  obtain ⟨hl,hn',hq,hc,hb,_,hf,hw⟩ := fixedPrecision hN m n q
  have hp := precisionPos N
  have hl' : fixedFactor m n q * precision N ≤ L :=
    Nat.mul_le_mul_right _ (by unfold sourceFactor; omega)
  have he (k : ℕ) (hk : k ≤ sourceFactor m n q d D) : k*precision N ≤ L :=
    Nat.mul_le_mul_right _ hk
  have hr : 6*a+84 ≤ L := by
    have := he (6*d+84) (by unfold sourceFactor; omega)
    rw [Nat.add_mul, Nat.mul_assoc 6] at this
    omega
  have hR : 6*A+84 ≤ L := by
    have := he (6*D+84) (by unfold sourceFactor; omega)
    rw [Nat.add_mul, Nat.mul_assoc 6] at this
    omega
  have hv (i : Fin n) : Bounded L (nodeSamples n N w i) :=
    (sampleLinear hn N i.val w).up (he _ (by unfold sourceFactor; omega))
  have g := largeGrid hN
  have hroom := g.room
  have hprec := g.prec
  have hx : 14*(2*precision N)+3*A+69 ≤ L := by
    have := he (28+3*D+69) (by unfold sourceFactor; omega)
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 3] at this
    omega
  exact ⟨⟨by omega,by omega,hs,g.pos⟩,preparedTables (hn'.trans hl') hr (hb.trans hl') hv,
    preparedTables (hn'.trans hl') hR (hb.trans hl') hv,
    (scaleInput (N:=N) (gridFits g.prec) A).up hx,
    hq.trans hl',by omega,hf.trans hl',hw.trans hl'⟩

#print axioms fieldsBuilt
#print axioms packetBuilt
end Rectangles.Analysis.Digits.Fast.RegularCount
