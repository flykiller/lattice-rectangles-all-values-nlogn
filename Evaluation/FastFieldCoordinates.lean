import FastFieldInterval

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Line.Fixed Level
open TransferWidth (Fr Scalar)
open Series (Fraction)
variable {L D E N s l i e n b : ℕ} {u v : VecZ} {x y : ℤ}

theorem scalarNeg (h : Scalar L x) : Scalar L (-x) := by
  simpa only [Scalar,CyclicRow.Width.Small,abs_neg] using h

theorem scalarPow (h : Scalar L x) (m : ℕ) : Scalar (L*m) (x^m) := by
  rw [Scalar,CyclicRow.Width.Small,abs_pow,pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

theorem scalarPowTwo (k : ℕ) : Scalar k (2^k) := by
  rw [Scalar,CyclicRow.Width.Small,abs_of_nonneg (by positivity)]

theorem nearestBound (hx : Scalar D x) (hy : Scalar E y) :
    Scalar (max (1+D) E+1) (nearest x y) := by
  have ht : Scalar 1 2 := by unfold Scalar CyclicRow.Width.Small; decide
  have hn := ((ht.prod hx).up (le_max_left _ E)).sum (hy.up (le_max_right (1+D) _))
  rw [Scalar,CyclicRow.Width.Small,← Int.natCast_natAbs]
  exact_mod_cast (Int.natAbs_ediv_le_natAbs _ _).trans (absNat hn)

structure CoordData (L N s : ℕ) : Prop where
  room : 16 ≤ L
  prec : precision N + 1 ≤ L
  sample : s < grid N
  pos : 0 < N

namespace CoordData

theorem den (g : CoordData L N s) : Scalar L (denominator N) :=
  scalarNat (gridFits g.prec)

theorem modulus (g : CoordData L N s) : Scalar L (Short.modulus N) := by
  simpa only [Short.modulus,denominator,Nat.cast_pow,Nat.cast_ofNat] using g.den

theorem index (g : CoordData L N s) : Scalar L s :=
  scalarNat (g.sample.le.trans (gridFits g.prec))

theorem root (g : CoordData L N s) : N.sqrt ≤ 2^L :=
  sqrtFits (Nat.le_of_succ_le g.prec)

theorem width (g : CoordData L N s) : Scalar L (Short.width N) := by
  have h := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr g.root
  exact scalarNat (Nat.pow_le_pow_right (by decide) (by omega))

theorem rad (g : CoordData L N s) : Scalar L (Short.radius N) := by
  have h : Nat.clog 2 (N+2)+1 ≤ L := g.prec
  exact scalarNat (Nat.pow_le_pow_right (by decide) (by omega))

theorem coeff (g : CoordData L N s) : Scalar (L+2) (2*(Nat.clog 2 (N+2):ℤ)+69) := by
  have hl := g.room
  have ht : Scalar 1 2 := by unfold Scalar CyclicRow.Width.Small; decide
  have hu : Scalar 7 69 := by unfold Scalar CyclicRow.Width.Small; decide
  have hm := scalarNat ((Nat.le_of_succ_le g.prec).trans Nat.lt_two_pow_self.le)
  exact ((ht.prod hm).sum (hu.up (by omega))).up (by omega)

theorem rate (g : CoordData L N s) : Fr (L+4) (Parts.rate N s) := by
  have h9 : Scalar 4 9 := by unfold Scalar CyclicRow.Width.Small; decide
  exact ⟨(h9.prod g.index).up (by omega),g.coeff.up (by omega),
    (h9.prod g.den).up (by omega),by change (0:ℤ) < 9*denominator N; unfold denominator; positivity⟩

theorem axisA (g : CoordData L N s) (hl : l ≤ N.sqrt) : Fr (6*L) (Parts.axisA N s l) := by
  have hh := g.room
  have hi := scalarNat (hl.trans g.root)
  have ht := nearestBound (g.index.prod hi) g.den
  exact ((g.rate.mul (intBound hi)).add (oppositeBound (intBound ht))).up (by omega)

theorem axisB (g : CoordData L N s) : Fr (6*L) (Parts.axisB N s) := by
  have hh := g.room
  have ht := nearestBound g.index g.den
  exact ((g.rate.add (oppositeBound (intBound ht))).mul (intBound g.width)).up (by omega)

theorem horizontal (g : CoordData L N s) (hx : Scalar (2*L) x) (hi : Scalar L i) :
    Scalar (10*L) (Short.horizontal N x (denominator N) i) := by
  have hl := g.room
  have hc : Scalar 14 16384 := by unfold Scalar CyclicRow.Width.Small; decide
  have hy := (nearestBound hx g.den).prod g.den
  have hz := (hx.up (show 2*L ≤ max (1+2*L) L+1+L by omega)).diff hy
  exact (nearestBound (((hz.prod hi).prod hc).prod (scalarPow g.rad 3)) g.den).up (by omega)

theorem vertical (g : CoordData L N s) (hi : Scalar L i) :
    Scalar (10*L) (Short.vertical N i) := by
  have hl := g.room
  have hc : Scalar 14 16384 := by unfold Scalar CyclicRow.Width.Small; decide
  have h9 : Scalar 4 9 := by unfold Scalar CyclicRow.Width.Small; decide
  exact (nearestBound (((g.coeff.prod hi).prod hc).prod (scalarPow g.rad 3))
    (h9.prod g.modulus)).up (by omega)

theorem key (g : CoordData L N s) (hl : l ≤ N.sqrt) :
    let k := Short.key N s (denominator N) l
    Bounded (10*L) k.1 ∧ Bounded (10*L) k.2 := by
  have hi := scalarNat (hl.trans g.root)
  have ho : Scalar L ((1:ℕ):ℤ) := scalarNat Nat.one_le_two_pow
  exact ⟨⟨g.horizontal ((g.index.prod hi).up (by omega)) ho,g.vertical hi⟩,
    ⟨g.horizontal (g.index.up (by omega)) g.width,g.vertical g.width⟩⟩

theorem localZ (g : CoordData L N s) {t : Fraction} (ht : Fr (6*L) t) (hv : Bounded (10*L) v) :
    Fr (22*L) (Parts.localZ N t v) := by
  have hl := g.room
  have hc : Scalar 13 8192 := by unfold Scalar CyclicRow.Width.Small; decide
  have he := hc.prod (scalarPow g.rad 3)
  exact ((ht.mul (intBound he)).add
    (oppositeBound (dyadicBound (by omega : 1 ≤ 10*L) hv))).up (by omega)

theorem coords (g : CoordData L N s) (hl : l ≤ N.sqrt) :
    Fr (22*L) (Parts.coords N s l).1 ∧ Fr (22*L) (Parts.coords N s l).2 :=
  ⟨g.localZ (g.axisA hl) (g.key hl).1,g.localZ g.axisB (g.key hl).2⟩

theorem leaf (g : CoordData L N s) (hw : 22*L ≤ D) (hn : n ≤ D) (hb : b ≤ D)
    (he : e ≤ N.sqrt) {t : Slice}
    (hv : ∀ i < n, ∀ j ≤ i, Bounded D (item t i j).1 ∧ Bounded D (item t i j).2) :
    LeafData D n N s e b t := by
  have hl : floorBlock (Level.width N 2) e ≤ N.sqrt :=
    (Nat.div_mul_le_self (e-1) _).trans ((Nat.sub_le e 1).trans he)
  exact ⟨hn,hb,g.root.trans (Nat.pow_le_pow_right (by decide) (by omega)),Nat.sqrt_pos.mpr g.pos,
    he,(g.coords hl).1.up hw,(g.coords hl).2.up hw,hv⟩

end CoordData
#print axioms CoordData.coords
#print axioms CoordData.leaf
end Rectangles.Analysis.Digits.Fast.RegularCount
