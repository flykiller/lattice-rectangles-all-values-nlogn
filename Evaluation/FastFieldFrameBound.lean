import FastFieldCoordinates
import FastChartSize

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Line.Fixed Level
open TransferWidth (Fr Scalar)
open Series (Fraction)
open Interp (Ball)
open Online (chartSize)
variable {L D E N s : ℕ} {u v : VecZ} {x y : ℤ} {C : ChartZ} {T : Fields.Bank}

theorem scalarFromAbs (h : x.natAbs ≤ 2^L) : Scalar L x := by
  rw [Scalar,CyclicRow.Width.Small,← Int.natCast_natAbs]
  exact_mod_cast h

theorem scalarZero (D : ℕ) : Scalar D 0 := (fitsNat (Nat.zero_le (2^D))).frac.im

theorem ratioFields (hu : Bounded D u) (hv : Bounded D v) (hn : v ≠ 0) :
    Fr (D+D+1) (Series.ratioZ u v) := by
  refine ⟨(hu.1.prod hv.1).sum (hu.2.prod hv.2), (hu.2.prod hv.1).diff (hu.1.prod hv.2),?_,?_⟩
  · simp only [Series.ratioZ,pow_two]
    exact (hv.1.prod hv.1).sum (hv.2.prod hv.2)
  · change 0 < v.1^2 + v.2^2
    by_cases h : v.1 = 0
    · have h2 : v.2 ≠ 0 := fun h2 => hn (Prod.ext h h2)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)

theorem recip (hv : Bounded D v) (hn : v ≠ 0) :
    Fits (D+D+1) (Interp.recipZ v) :=
  ⟨ratioFields (u:=(1,0)) ⟨(fitsNat (Nat.one_le_two_pow (n:=D))).frac.den, scalarZero D⟩ hv hn,
    Nat.one_le_two_pow⟩

theorem snap (hb : Box.bits N ≤ D) (hu : Bounded D u) (hv : Bounded D v) (hn : v ≠ 0) :
    Bounded (3*D+3) (Box.snap N u v) := by
  have hh := ratioFields hu hv hn
  have hk := scalarPowTwo (Box.bits N)
  rw [Box.snap,ite_eq_right hh.pos.ne']
  exact ⟨(nearestBound (hh.re.prod hk) hh.den).up (by omega),
    (nearestBound (hh.im.prod hk) hh.den).up (by omega)⟩

theorem offset (hb : Box.bits N ≤ D) (hu : Bounded D u) (hv : Bounded D v) (hn : v ≠ 0) :
    Fits (6*D+10) (Fields.offset N u v) := by
  have hx := opFits .product (exactInput hu) (recip hv hn)
  have hy := exactScaled (b:=Box.bits N) (by omega : Box.bits N ≤ 3*D+3) (snap hb hu hv hn)
  have ht : Fits (3*D+3+1) (Interp.exactZ (Box.bits N) (Box.snap N u v)).neg :=
    ⟨oppositeBound hy.frac,hy.cap⟩
  exact (opFits .plus hx ht).up (by omega)

namespace CoordData

theorem axis (g : CoordData L N s) (hx : Scalar L x) (hy : Scalar L y) {d : ℕ} (hd : d ≤ 2^L) :
    Bounded (5*L) (Box.axis N s (denominator N) x y d) := by
  have hl := g.room
  have h9 : Scalar 4 9 := by unfold Scalar CyclicRow.Width.Small; decide
  exact ⟨((((scalarNeg hx).prod g.coeff).prod g.den).prod (scalarNat hd)).up (by omega),
    (((((g.index.prod hx).diff (hy.prod g.den)).prod h9).prod g.modulus).prod
      (scalarNat hd)).up (by omega)⟩

theorem boxBits (g : CoordData L N s) : Box.bits N ≤ 5*L := by
  have hl := g.room
  have hp : Nat.clog 2 (N+2)+1 ≤ L := g.prec
  unfold Box.bits
  dsimp only
  omega

theorem axisNonzero (N s : ℕ) (ha : 0 < C.s.A) (hc : C.s.a ≠ 0 ∨ C.j ≠ 0) :
    Box.axisA N s (denominator N) C ≠ 0 := by
  have hm : (denominator N:ℤ) ≠ 0 := by unfold denominator; positivity
  have ht : Short.modulus N ≠ 0 := by unfold Short.modulus; positivity
  have hu : (C.s.A:ℤ) ≠ 0 := by positivity
  have hf : 2*(Nat.clog 2 (N+2):ℤ)+69 ≠ 0 := by positivity
  intro h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [Box.axisA,Box.axis,Prod.fst_zero,mul_eq_zero,neg_eq_zero,
    hf,hm,hu,or_false] at hx
  have hj := hc.resolve_left (not_not.mpr hx)
  simp only [Box.axisA,Box.axis,Prod.snd_zero,hx,mul_zero,zero_sub,mul_eq_zero,
    neg_eq_zero,hj,hm,hu,ht,OfNat.ofNat_ne_zero,or_self] at hy

theorem weights (g : CoordData L N s) (h : chartSize C ≤ 2^L) (p : Bool) (i : Fin 3) :
    Fits (2*L+3) (Fields.weights N C p i) := by
  unfold Fields.weights
  split
  · have hx : Scalar L (if i.val = 0 then C.o.1 else if i.val = 1 then C.s.a else C.s.b) := by
      unfold chartSize at h
      split_ifs <;> apply scalarFromAbs <;> omega
    exact (opFits .product (exactInput (z:=(_,0)) ⟨hx,scalarZero L⟩)
       (rational Nat.one_le_two_pow g.root (Nat.sqrt_pos.mpr g.pos))).up (by omega)
  · apply fitsNat
    split <;> first | exact Nat.one_le_two_pow | exact Nat.zero_le _

theorem frame (g : CoordData L N s) (h : chartSize C ≤ 2^L)
    (hn : Box.axisA N s (denominator N) C ≠ 0)
    (hs : Fr L T.poly.scale) (hi : Fits L T.invScale) :
    let f := Fields.frame N s T C
    Fits (32*L) f.x ∧ Fits (32*L) f.y ∧ Fits (32*L) f.z ∧ Fits (32*L) f.inv := by
  have hl := g.room
  unfold chartSize at h
  have ht (x : ℤ) (hx : x.natAbs ≤ 2^L) := scalarFromAbs hx
  have hv : Bounded (5*L) (Box.axisA N s (denominator N) C) :=
    g.axis (ht _ (by omega)) (ht _ (by omega)) (by omega)
  have hx := g.axis (ht C.o.1 (by omega)) (ht C.o.2 (by omega)) (d:=1) Nat.one_le_two_pow
  have hy := g.axis (ht C.s.b (by omega)) (ht C.k (by omega)) (d:=C.s.B) (by omega)
  have hh : Fits L ⟨T.poly.scale,8⟩ :=
    ⟨hs,Nat.le_trans (by decide : 8 ≤ 2^3) (Nat.pow_le_pow_right (by decide) (by omega))⟩
  exact ⟨(offset g.boxBits hx hv hn).up (by omega),(offset g.boxBits hy hv hn).up (by omega),
    (opFits .product hh (exactInput hv)).up (by omega),
    (opFits .product hi (recip hv hn)).up (by omega)⟩

end CoordData
#print axioms CoordData.frame
end Rectangles.Analysis.Digits.Fast.RegularCount
