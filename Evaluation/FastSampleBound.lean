import FastSampleCore
import FastSampleNorm

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Line.Fixed RegData
open Poles (primitiveRoot)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N n : ℕ}

noncomputable def samplePoint (n N i : ℕ) := root n ^ i / (denom N:ℂ)

theorem sampleDenom (N : ℕ) : 2 ≤ (denom N:ℝ) := by
  have hh : 1 ≤ Short.radius N := Nat.one_le_two_pow
  exact_mod_cast (show 2 ≤ denom N by unfold denom; omega)

theorem samplePointNorm (hn : 0 < n) (N i : ℕ) : ‖samplePoint n N i‖ = 1/(denom N:ℝ) := by
  rw [samplePoint,norm_div,norm_pow,(primitiveRoot hn).norm'_eq_one hn.ne',one_pow,
    Complex.norm_natCast]

theorem sampleGood (hn : 0 < n) (N i : ℕ) (w : Bool) :
    Good (RegData.remainder n N w i) (sampleTarget w (samplePoint n N i)) := by
  have hp : Good (RegData.point n N i) (samplePoint n N i) :=
    (goodPhase hn i).divideNat (by unfold denom Short.radius; positivity)
  obtain ⟨hz,hi,he,hq⟩ := nodeSeparation (sampleDenom N) (samplePointNorm hn N i)
  have ht := hp.inverse (Q:=denom N) hz hi
  have hh := (LeafBank.expGood hp).kernel (Q:=2*denom N) he (by
    rw [Nat.cast_mul,Nat.cast_ofNat]; exact hq)
  cases w <;> simp only [RegData.remainder,sampleTarget,Bool.false_eq_true,ite_true,ite_false]
  · exact hh.1.plus ht
  · exact hh.2.minus (ht.product ht)

theorem sampleWidthBound (hn : 0 < n) (N i : ℕ) (w : Bool) :
    Bounded (12+2*Catalogue.scale N+Catalogue.sampleWidth n N) (RegData.sample n N w i) := by
  let b := Catalogue.sampleWidth n N
  let y := sampleTarget w (samplePoint n N i)
  have ha : ‖unpack b (RegData.sample n N w i) - y‖ ≤ stepSize b :=
    LeafBank.probeBound (sampleGood hn N i w) b (k:=b+16) (by omega)
  have he : 16*(denom N:ℝ)^2 = (2:ℝ)^(12+2*Catalogue.scale N) := by
    simp only [denom,Short.radius,Catalogue.scale,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      pow_add, mul_comm 2 ((Nat.clog 2 (N+2)+9)/10),pow_mul]
    ring
  apply unpackBound
  have hh := norm_add_le (unpack b (RegData.sample n N w i) - y) y
  rw [sub_add_cancel] at hh
  exact (hh.trans (add_le_add (ha.trans (stepSmall _)) le_rfl)).trans
    ((add_comm _ _).trans_le ((targetSize (sampleDenom N) (samplePointNorm hn N i) w).trans_eq he))

theorem sampleLinear (hn : 0 < n) (N i : ℕ) (w : Bool) :
    Bounded ((14+2*n+Nat.clog 2 n)*precision N) (RegData.sample n N w i) := by
  have hp := precisionPos N
  have hs : Catalogue.scale N ≤ precision N := by unfold Catalogue.scale precision; omega
  have hb := samplePrecision n N
  apply (sampleWidthBound hn N i w).up
  rw [Nat.add_assoc 14, Nat.add_mul 14]
  omega

#print axioms sampleGood
#print axioms sampleLinear
end Rectangles.Analysis.Digits.Fast.RegularCount
