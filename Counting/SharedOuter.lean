import SharedTile
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset
open scoped Classical
variable {N s m l r : ℕ}

theorem outerBound {C t W L : ℝ} {u v p : VecZ} (hc : 0 < C) (hw : 0 ≤ W)
    (hp : sizeZ C t u * sizeZ C t v ≤ 3*C) (hi : p ∈ tileZ C t W L u v) :
    |errY C t (decodeZ u v p)| ≤ 12*W := by
  obtain ⟨h1,h2⟩ := mem_product.mp hi
  have he : errY C t (decodeZ u v p) =
      ((p.1:ℝ)-centerZ t L v)*errY C t u + ((p.2:ℝ)- -centerZ t L u)*errY C t v := by
    unfold decodeZ errY centerZ
    push_cast
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hu : 0 ≤ sizeZ C t u := (abs_nonneg _).trans (le_max_left _ _)
  have hv : 0 ≤ sizeZ C t v := (abs_nonneg _).trans (le_max_left _ _)
  have hf (x : VecZ) : |errY C t x| ≤ sizeZ C t x := le_max_right _ _
  refine (add_le_add (mul_le_mul (spanIff.mp h1) (hf u) (abs_nonneg _) (by unfold reachZ; positivity))
    (mul_le_mul (spanIff.mp h2) (hf v) (abs_nonneg _) (by unfold reachZ; positivity))).trans ?_
  rw [reachZ,reachZ,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_le_iff₀ hc]
  linarith only [mul_le_mul_of_nonneg_left hp hw]

theorem unshift {x C t W : ℝ} {v : VecZ} (h : 0 < extentZ x (reachZ C t W v)) {i : ℤ}
    (hi : i ∈ Icc (0:ℤ) (extentZ x (reachZ C t W v))) :
    cornerZ x (reachZ C t W v)+i ∈ spanZ x (reachZ C t (3*W) v) := by
  let d := reachZ C t W v
  have he : reachZ C t (3*W) v = 3*d := by unfold d reachZ; ring
  have ht := spanExtent h
  have hw : (i:ℝ) ≤ extentZ x d := by exact_mod_cast (mem_Icc.mp hi).2
  have hi' : 0 ≤ (i:ℝ) := by exact_mod_cast (mem_Icc.mp hi).1
  rw [spanIff,he,cornerZ,Int.cast_add,abs_le]
  change -(3*d) ≤ (⌈x-d⌉:ℝ)+i-x ∧ (⌈x-d⌉:ℝ)+i-x ≤ 3*d
  change (extentZ x d:ℝ)+1 ≤ 4*d at ht
  constructor <;> linarith [Int.le_ceil (x-d),Int.ceil_lt_add_one (x-d)]

theorem axesArea {C t W : ℝ} {u v : VecZ}
    (hc : 0 < C) (hp : sizeZ C t u * sizeZ C t v ≤ 3*C) :
    4*reachZ C t W v * (4*reachZ C t W u) ≤ 192*W^2/C := by
  unfold reachZ
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg W)]

theorem tileSpace (hm : 0 < m) (hk : m ≤ 2*N.sqrt)
    (ha : 0 < (tileChart N s m l r).s.A) (hb : 0 < (tileChart N s m l r).s.B) :
    let S := (tileChart N s m l r).s
    (gridBox S.A S.B).card ≤ 192*rad N^2 := by
  have hc : 0 < factorZ m := zero_lt_one.trans_le (factorPos hm)
  have hw : 0 ≤ windowZ N m := by unfold windowZ growthR; positivity
  have h1 := spanExtent ha
  have h2 := spanExtent hb
  have ht := (mul_le_mul h1 h2 (by positivity)
    (le_trans (by positivity) h1)).trans (axesArea hc (basisBound hm hk (middle N s m)).2)
  rw [show 192*windowZ N m^2/factorZ m = 192*(growthR N)^2 by
    unfold windowZ factorZ; field_simp; ring,← radEq] at ht
  intro S
  rw [gridCard]
  exact_mod_cast ht

theorem tileDrift (hm : 0 < m) (hk : m ≤ 2*N.sqrt)
    (ha : 0 < (tileChart N s m l r).s.A) (hb : 0 < (tileChart N s m l r).s.B)
    (p : VecZ) (hi : p ∈ areaZ (tileChart N s m l r).s) :
    let C := tileChart N s m l r
    |middle N s m * idx C p - liftAt C p| ≤ 36*(uniformPlan N m).H := by
  intro C
  have ht := (clipIff p).mp hi
  let o := cornerPair N s m l
  let b := basisZ N m (middle N s m)
  have hg : (o.1+p.1,o.2+p.2) ∈
      tileZ (factorZ m) (middle N s m) (3*windowZ N m) l b.1 b.2 :=
    mem_product.mpr ⟨unshift ha (mem_product.mp ht.1).1,unshift hb (mem_product.mp ht.1).2⟩
  have hc : 0 < factorZ m := zero_lt_one.trans_le (factorPos hm)
  have hw : 0 ≤ windowZ N m := by unfold windowZ growthR; positivity
  have he := outerBound hc (show 0 ≤ 3*windowZ N m by positivity) (basisBound hm hk (middle N s m)).2 hg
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
