import FastChartCore
import FastFieldUniform

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Line.Fixed Strip
open TransferWidth (Scalar)
variable {L H R m : ℕ} {a D : ℤ} {u v : VecZ}

-- Both the shear and the rotation used for a recursive call preserve orientation.
theorem reduceCross (a D : ℤ) (m t : ℕ) (u v : VecZ) :
    let b := reduceInt a D m t u v
    crossZ b.1 b.2 = crossZ u v := by
  induction t generalizing u v with
  | zero => rfl
  | succ t ih =>
    rw [reduceInt]
    dsimp only
    split
    · simp only [crossZ]; ring
    · rw [ih]
      simp only [crossZ]
      ring

theorem chartCross (N s m l r : ℕ) :
    let C := chart N s m l r
    C.s.a*C.k - C.j*C.s.b = 1 := by
  change crossZ (basis N s m).1 (basis N s m).2 = 1
  unfold basis
  exact (reduceCross _ _ _ _ _ _).trans (by decide)

theorem negNorm (a D : ℤ) (m : ℕ) (u : VecZ) :
    normZ a D m (-u.1,-u.2) = normZ a D m u := by
  have he : ordinate a D m (-u.1,-u.2) = -ordinate a D m u := by
    simp only [ordinate]; ring
  simp only [normZ,he,abs_neg]

theorem normWidth (ha : Scalar L a) (hd : Scalar L D) (hm : Scalar L m)
    (hu : Bounded R u) : Scalar (3*L+R+3) (normZ a D m u) := by
  have h4 : Scalar 2 4 := by unfold Scalar CyclicRow.Width.Small; decide
  have hy := (h4.prod (scalarPow hm 2)).prod ((ha.prod hu.1).diff (hd.prod hu.2))
  have hx : Scalar R |u.1| := by simpa only [Scalar,CyclicRow.Width.Small,abs_abs] using hu.1
  unfold normZ
  rw [Scalar,CyclicRow.Width.Small,abs_of_nonneg (le_sup_of_le_right (abs_nonneg _))]
  exact max_le ((le_abs_self _).trans ((hx.prod hd).up (by omega))) (hy.up (by omega))

theorem normComponents (hd : 0 < D) (hu : normZ a D m u ≤ 2^H) :
    Scalar H u.1 ∧ Scalar H (ordinate a D m u) := by
  have hx := (le_max_left _ _).trans hu
  have hp : |u.1| ≤ |u.1| * D := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ D by omega) (abs_nonneg u.1)
  exact ⟨hp.trans hx,(le_max_right _ _).trans hu⟩

theorem normVec (ha : Scalar L a) (hd : 0 < D) (hm : 0 < m)
    (hu : normZ a D m u ≤ 2^H) : Bounded (L+H+1) u := by
  obtain ⟨hx,hy⟩ := normComponents hd hu
  have hD : 1 ≤ D := by omega
  have hm' : 1 ≤ 4*(m:ℤ)^2 := by
    have hh : 0 < 4*(m:ℤ)^2 := by positivity
    omega
  have ht : Scalar H (a*u.1-D*u.2) := by
    rw [Scalar,CyclicRow.Width.Small,ordinate,abs_mul,abs_of_pos (by omega : 0 < 4*(m:ℤ)^2)] at hy
    exact (le_mul_of_one_le_left (abs_nonneg _) hm').trans hy
  have he := (ha.prod hx).diff (ht.up (show H ≤ L+H by omega))
  rw [sub_sub_cancel,CyclicRow.Width.Small,abs_mul,abs_of_pos hd] at he
  exact ⟨hx.up (by omega),(le_mul_of_one_le_left (abs_nonneg _) hD).trans he⟩

theorem quotientWidth {x y : ℤ} (hx : Scalar H x) (hy : Scalar H y) :
    Scalar (H+2) (quotient x y) := by
  unfold quotient
  split
  · exact (nearestBound (scalarNeg hx) (scalarNeg hy)).up (by omega)
  split
  · exact scalarZero _
  · exact (nearestBound hx hy).up (by omega)

theorem pivotWidth (hd : 0 < D) (hu : normZ a D m u ≤ 2^H)
    (hv : normZ a D m v ≤ 2^H) : Scalar (H+2) (pivotInt a D m u v) := by
  obtain ⟨hx,hy⟩ := normComponents hd hu
  obtain ⟨hz,hw⟩ := normComponents hd hv
  unfold pivotInt
  split
  · exact quotientWidth hz hx
  · exact quotientWidth hw hy

-- Only a strict decrease can cause recursion. Bound the exit shear separately.
theorem reduceWidth (ha : Scalar L a) (hd : 0 < D) (hm : 0 < m)
    (t : ℕ) (hu : normZ a D m u ≤ 2^H) (hv : normZ a D m v ≤ 2^H) :
    let b := reduceInt a D m t u v
    Bounded (L+2*H+4) b.1 ∧ Bounded (L+2*H+4) b.2 := by
  induction t generalizing u v with
  | zero =>
    exact ⟨(normVec ha hd hm hu).up (by omega),(normVec ha hd hm hv).up (by omega)⟩
  | succ t ih =>
    rw [reduceInt]
    dsimp only
    split
    · have h := normVec ha hd hm hu
      have g := (normVec ha hd hm hv).up (show L+H+1 ≤ H+2+(L+H+1) by omega)
      have k := pivotWidth hd hu hv
      exact ⟨h.up (by omega),((g.1.diff (k.prod h.1)).up (by omega)),
        ((g.2.diff (k.prod h.2)).up (by omega))⟩
    · apply ih
      · have : 0 ≤ (2:ℤ)^H := by positivity
        omega
      · rwa [negNorm]

#print axioms chartCross
#print axioms reduceWidth
end Rectangles.Analysis.Digits.Fast.RegularCount
