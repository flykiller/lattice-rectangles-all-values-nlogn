import SharedOuter
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset
open scoped Classical
variable {N s m l r : ℕ} {u v z : VecZ} {C t W L : ℝ}

def horizontal (C t : ℝ) (u : VecZ) :=
  0 < |(u.1:ℝ)| ∧ |errY C t u| ≤ |(u.1:ℝ)|

theorem pivotHorizontal (hc : 1 ≤ C) (h : crossZ u v = 1)
    (hs : 3*sizeZ C t u ≤ 4*sizeZ C t (shrink C t u v)) :
    horizontal C t u ∨ horizontal C t (shrink C t u v) := by
  have hp := sizeMin (t:=t) hc h
  unfold sizeZ at hs hp
  by_cases ha : |errY C t u| ≤ |(u.1:ℝ)|
  · rw [max_eq_left ha] at hp
    exact Or.inl ⟨by linarith,ha⟩
  rw [max_eq_right (le_of_not_ge ha)] at hs hp
  have hy : |errY C t (shrink C t u v)| ≤ |errY C t u|/2 := by
    have hw : errY C t (shrink C t u v) =
        errY C t v - round (errY C t v/errY C t u)*errY C t u := by
      simp only [shrink,pivotZ,ite_eq_right ha]
      simp only [shear,errY,Int.cast_sub,Int.cast_mul]
      ring
    rw [hw]
    exact roundAxis (abs_pos.mp (by linarith)) _
  rcases le_total |errY C t (shrink C t u v)| |((shrink C t u v).1:ℝ)| with h'|h'
  · rw [max_eq_left h'] at hs
    exact Or.inr ⟨by linarith,h'⟩
  · rw [max_eq_right h'] at hs
    linarith

theorem horizontalFuel (hc : 1 ≤ C) (n : ℕ) (h : crossZ u v = 1)
    (hf : sizeZ C t u < (4/3:ℝ)^n) :
    let b := reduceZ C t n u v
    horizontal C t b.1 ∨ horizontal C t b.2 := by
  induction n generalizing u v with
  | zero => rw [pow_zero] at hf; exact False.elim ((not_lt.mpr (sizeMin hc h)) hf)
  | succ n ih =>
    rw [reduceZ]
    dsimp only
    split
    · exact pivotHorizontal hc h (by assumption)
    · rename_i hs
      apply ih
      · have he : crossZ u (shrink C t u v) = 1 := shearDet h _
        unfold crossZ at *
        dsimp only
        linear_combination he
      · rw [pow_succ] at hf
        linarith

theorem basisHorizontal (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (t : ℝ) :
    let b := basisZ N m t
    horizontal (factorZ m) t b.1 ∨ horizontal (factorZ m) t b.2 := by
  have hc := factorPos hm
  apply horizontalFuel hc _ (by norm_num [crossZ] : crossZ (0,-1) (1,0) = 1)
  have he : sizeZ (factorZ m) t (0,-1) = factorZ m := by
    simp [sizeZ,errY,abs_of_pos (by linarith : 0 < factorZ m),max_eq_right (by linarith : 0 ≤ factorZ m)]
  rw [he,pow_mul]
  have hp : (N:ℝ)+2 ≤ (2:ℝ)^precision N := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (N+2)
  have hs : (m:ℝ)^2 ≤ 4*N := by
    exact_mod_cast (show m^2 ≤ 4*N by
      have hh := Nat.pow_le_pow_left hk 2
      have := Nat.sqrt_le N
      nlinarith)
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (2:ℝ) ≤ (4/3:ℝ)^3) (precision N+5))
  rw [pow_add]
  unfold factorZ
  linarith

-- One coordinate of the inverse basis suffices after clipping in x.
theorem horizontalDrift (hc : 0 < C) (hh : horizontal C t v)
    (hx : |(z.1:ℝ)-L| ≤ W)
    (hd : |(crossZ z v:ℝ)-centerZ t L v| ≤ reachZ C t (3*W) v) :
    |errY C t z| ≤ 7*W := by
  have he : errY C t z*v.1 = ((crossZ z v:ℝ)-centerZ t L v)*C +
      ((z.1:ℝ)-L)*errY C t v := by
    unfold crossZ centerZ errY
    push_cast
    ring
  rw [reachZ,sizeZ,max_eq_left hh.2,le_div_iff₀ hc] at hd
  apply le_of_mul_le_mul_right _ hh.1
  rw [← abs_mul,he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hc]
  exact (add_le_add hd (mul_le_mul hx hh.2 (abs_nonneg _) ((abs_nonneg _).trans hx))).trans_eq
    (by ring)

theorem clipBound {p : VecZ} (hc : 0 < C) (hd : crossZ u v = 1)
    (hh : horizontal C t u ∨ horizontal C t v)
    (hi : p ∈ tileZ C t (3*W) L u v)
    (hx : |((decodeZ u v p).1:ℝ)-L| ≤ W) : |errY C t (decodeZ u v p)| ≤ 7*W := by
  rw [← encodeDecode hd p] at hi
  obtain ⟨ha,hb⟩ := mem_product.mp hi
  rcases hh with hh|hh
  · apply horizontalDrift hc hh hx
    have he := spanIff.mp hb
    let a := decodeZ u v p
    change |(crossZ u a:ℝ)- -centerZ t L u| ≤ _ at he
    rw [show crossZ u a = -crossZ a u by unfold crossZ; ring,Int.cast_neg,neg_sub_neg,abs_sub_comm] at he
    exact he
  · exact horizontalDrift hc hh hx (spanIff.mp ha)

theorem clippedTileDrift (hm : 0 < m) (hk : m ≤ 2*N.sqrt)
    (ha : 0 < (tileChart N s m l r).s.A) (hb : 0 < (tileChart N s m l r).s.B)
    (hlen : r-l ≤ 2*rad N*m) (p : VecZ) (hi : p ∈ areaZ (tileChart N s m l r).s) :
    let C := tileChart N s m l r
    |middle N s m * idx C p - liftAt C p| ≤ 7*(uniformPlan N m).H := by
  intro C
  have ht := (clipIff p).mp hi
  let o := cornerPair N s m l
  let b := basisZ N m (middle N s m)
  have hg : (o.1+p.1,o.2+p.2) ∈
      tileZ (factorZ m) (middle N s m) (3*windowZ N m) l b.1 b.2 :=
    mem_product.mpr ⟨unshift ha (mem_product.mp ht.1).1,unshift hb (mem_product.mp ht.1).2⟩
  have hc : 0 < factorZ m := zero_lt_one.trans_le (factorPos hm)
  have hw : 0 ≤ windowZ N m := by unfold windowZ growthR; positivity
  have hh : |((readZ N s m (o.1+p.1,o.2+p.2)).1:ℝ)-l| ≤ windowZ N m := by
    have hu := (moveCorner (N:=N) (s:=s) (m:=m) (l:=l) (r:=r) p).1
    change abscissa C p = (readZ N s m (o.1+p.1,o.2+p.2)).1 at hu
    rw [← hu,windowZ,← radEq]
    obtain ⟨hl,hr⟩ := ht.2
    change (l:ℤ) < abscissa C p at hl
    change abscissa C p ≤ (r:ℤ) at hr
    have hc' : |abscissa C p - (l:ℤ)| ≤ 2*(rad N:ℤ)*m := by
      rw [abs_of_nonneg (by omega)]
      exact_mod_cast (show abscissa C p - (l:ℤ) ≤ ↑(2*rad N*m:ℕ) by omega)
    exact_mod_cast hc'
  have he := clipBound hc (basisBound hm hk (middle N s m)).1 (basisHorizontal hm hk _) hg hh
  have ho : (idx C p:ℝ) = (abscissa C p:ℝ) := by
    rw [idx,← Int.cast_natCast,Int.toNat_of_nonneg (le_trans (Int.natCast_nonneg l) ht.2.1.le)]
  obtain ⟨h1,h2⟩ := moveCorner (N:=N) (s:=s) (m:=m) (l:=l) (r:=r) p
  change |factorZ m * (middle N s m * (readZ N s m (o.1+p.1,o.2+p.2)).1 -
    (readZ N s m (o.1+p.1,o.2+p.2)).2)| ≤ _ at he
  rw [ho,h1,h2]
  rw [abs_mul,abs_of_pos hc] at he
  apply le_of_mul_le_mul_left _ hc
  refine he.trans_eq ?_
  unfold windowZ factorZ uniformPlan
  dsimp only
  field_simp
  ring
end Rectangles.Analysis.Line
