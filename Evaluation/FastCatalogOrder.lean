import FastCatalogPrecision
namespace Rectangles.Analysis.Digits.Fast.Catalogue
open Line Line.Fixed Safe Far Finset
open Nodal (orders)
open Series (Fraction asC)
open Parts (plus plusEq timesQ timesQEq minus minusEq integer integerEq dyadic dyadicEq powerQ powerQEq)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k m q : ℕ}


def points (a b : ℕ) : List VecZ :=
  ((List.range (a+1)).map Nat.cast) ×ˢ ((List.range (b+1)).map Nat.cast)

theorem pointsPerm (a b : ℕ) : (points a b).Perm (gridBox a b).toList := by
  have hn (r : ℕ) : ((List.range (r+1)).map (Nat.cast : ℕ → ℤ)).Nodup :=
    List.nodup_range.map Nat.cast_injective
  apply (List.perm_ext_iff_of_nodup ((hn a).product (hn b)) (gridBox a b).nodup_toList).mpr
  rintro ⟨x,y⟩
  have he (r : ℕ) (u : ℤ) :
      u ∈ (List.range (r+1)).map Nat.cast ↔ 0 ≤ u ∧ u ≤ r := by
    simp only [List.mem_map,List.mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩
      omega
    · intro h
      exact ⟨u.toNat,by omega,by omega⟩
  simp only [List.mem_product,he,mem_toList,gridBox,mem_product,mem_Icc]

theorem keyInj {c : OrderCode} (hc : 0 < c.1.1) {x y : VecZ}
    (hx : x ∈ gridBox a b) (hy : y ∈ gridBox a b)
    (h : surrogate b c x = surrogate b c y) : x = y := by
  simp only [gridBox,mem_product,mem_Icc] at hx hy
  have hs : score b c.1 x.1 x.2 = score b c.1 y.1 y.2 := by
    unfold surrogate sortKey at h
    split at h <;> simpa using h
  let u := c.1.1*x.1+c.1.2*x.2
  let v := c.1.1*y.1+c.1.2*y.2
  change ((b:ℤ)+1)*u+x.2 = ((b:ℤ)+1)*v+y.2 at hs
  have he : u = v := by
    rcases lt_trichotomy u v with h1|h1|h1
    · have h2 := mul_le_mul_of_nonneg_left (show u+1 ≤ v by omega) (by omega : (0:ℤ) ≤ b+1)
      rw [mul_add,mul_one] at h2
      omega
    · exact h1
    · have h2 := mul_le_mul_of_nonneg_left (show v+1 ≤ u by omega) (by omega : (0:ℤ) ≤ b+1)
      rw [mul_add,mul_one] at h2
      omega
  rw [he] at hs
  have hyx : x.2 = y.2 := by omega
  unfold u v at he
  rw [hyx] at he
  exact Prod.ext (mul_left_cancel₀ hc.ne' (add_right_cancel he)) hyx

def arrange (a b : ℕ) (c : OrderCode) :=
  (points a b).mergeSort (fun x y => decide (surrogate b c x ≤ surrogate b c y))

theorem arrangeEq (a b : ℕ) (c : OrderCode) (hc : 0 < c.1.1) :
    arrange a b c = (Build.sortRun (gridBox a b) (surrogate b c)).out := by
  rw [(Build.sortSpec _ _).1]
  let f := surrogate b c
  have hp : (arrange a b c).Perm (gridBox a b).toList :=
    (List.mergeSort_perm _ _).trans (pointsPerm a b)
  have ht : (sortedByZ (gridBox a b) f).Perm (gridBox a b).toList :=
    List.mergeSort_perm _ _
  refine List.Perm.eq_of_pairwise (le:=fun x y => f x ≤ f y) ?_ ?_
    (sortedProperties _ _).2.2 (hp.trans ht.symm)
  · intro x y hx hy h g
    exact keyInj hc (mem_toList.mp (hp.mem_iff.mp hx)) (mem_toList.mp (ht.mem_iff.mp hy))
      (le_antisymm h g)
  · have hh := List.pairwise_mergeSort (le:=fun i j => decide (f i ≤ f j))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact fun _ _ => le_total _ _) (points a b)
    simp only [decide_eq_true_eq] at hh
    exact hh

