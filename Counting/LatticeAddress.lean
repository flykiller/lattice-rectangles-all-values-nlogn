import LatticeReduce
noncomputable section
namespace Rectangles.Analysis.Line
open Finset
open scoped Classical
variable {u v z : VecZ} {C t W L : ℝ}

def encodeZ (u v z : VecZ) : VecZ := (crossZ z v,crossZ u z)
def decodeZ (u v p : VecZ) : VecZ := (p.1*u.1+p.2*v.1,p.1*u.2+p.2*v.2)
theorem decodeEncode (h : crossZ u v = 1) (z : VecZ) :
    decodeZ u v (encodeZ u v z) = z := by
  ext <;> simp only [decodeZ,encodeZ,crossZ] <;> unfold crossZ at h
  · linear_combination z.1*h
  · linear_combination z.2*h
theorem encodeDecode (h : crossZ u v = 1) (z : VecZ) :
    encodeZ u v (decodeZ u v z) = z := by
  ext <;> simp only [decodeZ,encodeZ,crossZ] <;> unfold crossZ at h
  · linear_combination z.1*h
  · linear_combination z.2*h

def centerZ (t L : ℝ) (v : VecZ) := L*(v.2-t*v.1)
def reachZ (C t W : ℝ) (v : VecZ) := 2*W*sizeZ C t v/C
def spanZ (a d : ℝ) := Icc ⌈a-d⌉ ⌊a+d⌋
def tileZ (C t W L : ℝ) (u v : VecZ) :=
  spanZ (centerZ t L v) (reachZ C t W v) ×ˢ
  spanZ (-centerZ t L u) (reachZ C t W u)

theorem spanIff {a d : ℝ} {k : ℤ} :
    k ∈ spanZ a d ↔ |(k:ℝ)-a| ≤ d := by
  rw [spanZ,mem_Icc,Int.ceil_le,Int.le_floor,abs_le]
  constructor <;> intro h <;> constructor <;> linarith

theorem reachBound (hc : 0 < C) (hx : |(z.1:ℝ)-L| ≤ W)
    (hy : |errY C t z| ≤ W) (v : VecZ) :
    |(crossZ z v:ℝ)-centerZ t L v| ≤ reachZ C t W v := by
  have he : ((crossZ z v:ℝ)-centerZ t L v)*C =
      errY C t z*v.1 - ((z.1:ℝ)-L)*errY C t v := by
    unfold crossZ centerZ errY
    push_cast
    ring
  rw [reachZ,le_div_iff₀ hc,← abs_of_pos hc,← abs_mul,he,abs_of_pos hc]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hw := (abs_nonneg _).trans hx
  exact (add_le_add (mul_le_mul hy (le_max_left _ _) (abs_nonneg _) hw)
    (mul_le_mul hx (le_max_right _ _) (abs_nonneg _) hw)).trans_eq (by unfold sizeZ; ring)

theorem tileContains (hc : 0 < C) (hx : |(z.1:ℝ)-L| ≤ W)
    (hy : |errY C t z| ≤ W) (u v : VecZ) :
    encodeZ u v z ∈ tileZ C t W L u v := by
  refine mem_product.mpr ⟨spanIff.mpr (reachBound hc hx hy v),spanIff.mpr ?_⟩
  change |(crossZ u z:ℝ)- -centerZ t L u| ≤ _
  rw [show crossZ u z = -crossZ z u by unfold crossZ; ring,Int.cast_neg,neg_sub_neg,abs_sub_comm]
  exact reachBound hc hx hy u

theorem spanSize {a d : ℝ} (h : 2 ≤ (spanZ a d).card) :
    ((spanZ a d).card:ℝ) ≤ 4*d := by
  rw [spanZ,Int.card_Icc] at h ⊢
  have hh : (2:ℤ) ≤ ⌊a+d⌋+1-⌈a-d⌉ := by omega
  have he : (2:ℝ) ≤ (⌊a+d⌋:ℝ)+1-⌈a-d⌉ := by
    exact_mod_cast (show (2:ℤ) ≤ ⌊a+d⌋+1-⌈a-d⌉ by omega)
  have heq : (((⌊a+d⌋+1-⌈a-d⌉).toNat):ℝ) = (⌊a+d⌋:ℝ)+1-⌈a-d⌉ := by
    exact_mod_cast (show (((⌊a+d⌋+1-⌈a-d⌉).toNat):ℤ) = ⌊a+d⌋+1-⌈a-d⌉ by omega)
  rw [heq]
  linarith [Int.floor_le (a+d),Int.le_ceil (a-d)]

theorem tileSize (hc : 0 < C) (hw : 0 ≤ W)
    (hp : sizeZ C t u * sizeZ C t v ≤ 3*C)
    (h1 : 2 ≤ (spanZ (centerZ t L v) (reachZ C t W v)).card)
    (h2 : 2 ≤ (spanZ (-centerZ t L u) (reachZ C t W u)).card) :
    ((tileZ C t W L u v).card:ℝ) ≤ 192*W^2/C := by
  rw [tileZ,card_product,Nat.cast_mul]
  have hv : 0 ≤ sizeZ C t v := (abs_nonneg _).trans (le_max_left _ _)
  refine (mul_le_mul (spanSize h1) (spanSize h2) (by positivity)
    (by unfold reachZ; positivity)).trans ?_
  unfold reachZ
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg W)]

theorem tileFlat (hc : 0 < C) (hw : 0 ≤ W)
    (hp : sizeZ C t u * sizeZ C t v ≤ 3*C) (L : ℝ) :
    ((tileZ C t W L u v).card:ℝ) ≤ 192*W^2/C ∨
    (∀ p ∈ tileZ C t W L u v, ∀ q ∈ tileZ C t W L u v, p.1 = q.1) ∨
    (∀ p ∈ tileZ C t W L u v, ∀ q ∈ tileZ C t W L u v, p.2 = q.2) := by
  by_cases h1 : 2 ≤ (spanZ (centerZ t L v) (reachZ C t W v)).card
  · by_cases h2 : 2 ≤ (spanZ (-centerZ t L u) (reachZ C t W u)).card
    · exact Or.inl (tileSize hc hw hp h1 h2)
    · exact Or.inr (Or.inr (fun p h q k => card_le_one.mp (Nat.le_of_lt_succ (not_le.mp h2))
        _ (mem_product.mp h).2 _ (mem_product.mp k).2))
  · exact Or.inr (Or.inl (fun p h q k => card_le_one.mp (Nat.le_of_lt_succ (not_le.mp h1))
        _ (mem_product.mp h).1 _ (mem_product.mp k).1))
end Rectangles.Analysis.Line
