import FastChartReduce

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Line.Fixed Strip
open TransferWidth (Scalar)
open Online (chartSize)
variable {L R N s m l r : ℕ} {a D x : ℤ} {u : VecZ}

theorem scalarQuot (hx : Scalar L x) (y : ℤ) : Scalar L (x/y) :=
  scalarFromAbs ((Int.natAbs_ediv_le_natAbs _ _).trans (absNat hx))

theorem integerRange (ha : Scalar L a) (hd : Scalar L D) (hm : Scalar L m)
    (hR : Scalar L r) (hx : Scalar L x) (hu : Bounded R u) :
    Bounded (4*L+R+4) (interval a D m r x u) := by
  have hc := (hx.prod ((hd.prod hu.2).diff (ha.prod hu.1))).prod hm
  have hg := hR.prod (normWidth ha hd hm hu)
  have he := hc.up (show L+(L+R+1)+L ≤ L+(3*L+R+3) by omega)
  exact ⟨(scalarNeg (scalarQuot (hg.diff he) _)).up (by omega),
    (scalarQuot (he.sum hg) _).up (by omega)⟩

theorem extentBound (hu : Bounded L u) : extent u ≤ 2^(L+1) := by
  have h := absNat (hu.2.diff hu.1)
  simp only [extent]
  split
  · exact Nat.zero_le _
  · exact Nat.pow_le_pow_right (by decide)
      ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega))

namespace CoordData

theorem chartParams (g : CoordData L N 0) (hs : s ≤ grid N) (hm : 0 < m) (hk : m ≤ 2^L) :
    Scalar (4*L) m ∧ Scalar (4*L) (slopeNum N s m) ∧ Scalar (4*L) (Strip.scale N m) ∧
    0 < Strip.scale N m := by
  have hL := g.room
  have hh := g.root
  have hi : Scalar (L+1) m := (scalarNat hk).up (by omega)
  have h16 : Scalar 4 16 := by unfold Scalar CyclicRow.Width.Small; decide
  have h2 : Scalar 1 2 := by unfold Scalar CyclicRow.Width.Small; decide
  have h1 : Scalar 0 1 := by unfold Scalar CyclicRow.Width.Small; decide
  have hc : Scalar (4+L+(L+1)) (cellCount N m) := (h16.prod (scalarNat hh)).prod hi
  have ht := h2.prod (scalarQuot ((scalarNat (hs.trans (gridFits g.prec))).prod hc) (Short.modulus N))
  refine ⟨hi.up (by omega), (ht.sum (h1.up (Nat.zero_le _))).up (by omega),
    (h2.prod hc).up (by omega), ?_⟩
  have : 0 < N.sqrt := Nat.sqrt_pos.mpr g.pos
  unfold Strip.scale cellCount
  positivity

theorem chartBasis (g : CoordData L N 0) (hs : s ≤ grid N) (hm : 0 < m) (hk : m ≤ 2^L) :
    Bounded (29*L) (basis N s m).1 ∧ Bounded (29*L) (basis N s m).2 := by
  obtain ⟨hi,ha,hd,hp⟩ := g.chartParams hs hm hk
  have hL := g.room
  have ho : Scalar 0 1 := by unfold Scalar CyclicRow.Width.Small; decide
  have hu : Bounded 0 (0,-1) := ⟨scalarZero _,scalarNeg ho⟩
  have hv : Bounded 0 (1,0) := ⟨ho,scalarZero _⟩
  have h := reduceWidth ha hp hm (3*(Nat.clog 2 (N+2)+5))
    ((le_abs_self _).trans (normWidth ha hd hi hu))
    ((le_abs_self _).trans (normWidth ha hd hi hv))
  exact ⟨h.1.up (by omega),h.2.up (by omega)⟩

theorem chartBound (g : CoordData L N 0) (hs : s ≤ grid N) (hm : 0 < m) (hk : m ≤ 2^L)
    (hl : l ≤ N.sqrt) (r : ℕ) : chartSize (chart N s m l r) ≤ 2^(75*L+3) := by
  obtain ⟨hi,ha,hd,_⟩ := g.chartParams hs hm hk
  obtain ⟨hu,hv⟩ := g.chartBasis hs hm hk
  have hL := g.room
  have hx := (scalarNat (hl.trans g.root)).up (show L ≤ 4*L by omega)
  have hr := g.rad.up (show L ≤ 4*L by omega)
  have hI := integerRange ha hd hi hr hx hv
  have hJ := integerRange ha hd hi hr (scalarNeg hx) hu
  have hA := extentBound hI
  have hB := extentBound hJ
  have ho := absNat ((hI.1.prod hu.1).sum (hJ.1.prod hv.1))
  have hp := absNat ((hI.1.prod hu.2).sum (hJ.1.prod hv.2))
  let M := 4*(4*L)+29*L+4+29*L+1
  change _ ≤ 2^M at ho hp
  have hc : 2^(4*(4*L)+29*L+4+1) ≤ 2^M := Nat.pow_le_pow_right (by decide) (by unfold M; omega)
  have hb : 2^(29*L) ≤ 2^M := Nat.pow_le_pow_right (by decide) (by unfold M; omega)
  have ht : 2^M*16 ≤ 2^(75*L+3) := by
    rw [show 16 = 2^4 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold M; omega)
  have h₁ := (absNat hu.1).trans hb
  have h₂ := (absNat hv.1).trans hb
  have h₃ := (absNat hu.2).trans hb
  have h₄ := (absNat hv.2).trans hb
  have hpos : 1 ≤ 2^M := Nat.one_le_two_pow
  apply le_trans _ ht
  simp only [chartSize,chart]
  omega

end CoordData

#print axioms CoordData.chartBasis
#print axioms CoordData.chartBound
end Rectangles.Analysis.Digits.Fast.RegularCount
