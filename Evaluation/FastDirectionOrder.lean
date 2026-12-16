import FastDirectionTable
namespace Rectangles.Analysis.Digits.Fast.Direction
open Line Line.Fixed Safe Far Finset
open Nodal (orders)
open Series (Fraction asC)
open Parts (plus plusEq timesQ timesQEq minus minusEq integer integerEq dyadic dyadicEq powerQ powerQEq)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k m q : ℕ}

open Build
variable {d D l r e : ℕ}

def dot (u p : VecZ) := u.1*p.1+u.2*p.2

theorem scoreLex {x y : VecZ} (hx : x ∈ gridBox a b) (hy : y ∈ gridBox a b) (u : VecZ) :
    score b u x.1 x.2 ≤ score b u y.1 y.2 ↔
      dot u x ≤ dot u y ∧ (dot u y ≤ dot u x → x.2 ≤ y.2) := by
  simp only [gridBox,mem_product,mem_Icc] at hx hy
  change ((b:ℤ)+1)*dot u x+x.2 ≤ ((b:ℤ)+1)*dot u y+y.2 ↔ _
  rcases lt_trichotomy (dot u x) (dot u y) with h|h|h
  · have hm := mul_le_mul_of_nonneg_left (show dot u x+1 ≤ dot u y by omega)
      (by omega : (0:ℤ) ≤ b+1)
    rw [mul_add,mul_one] at hm
    omega
  · rw [h]; omega
  · have hm := mul_le_mul_of_nonneg_left (show dot u y+1 ≤ dot u x by omega)
      (by omega : (0:ℤ) ≤ b+1)
    rw [mul_add,mul_one] at hm
    omega

theorem dotEq {u v : VecZ} (hu : 0 < u.1) (hv : 0 < v.1) (h : tilt u = tilt v)
    (x y : VecZ) : dot u x ≤ dot u y ↔ dot v x ≤ dot v y := by
  rw [tilt,tilt,div_eq_div_iff (by exact_mod_cast hu.ne') (by exact_mod_cast hv.ne')] at h
  have he : u.2*v.1 = v.2*u.1 := by exact_mod_cast h
  have hh (t : VecZ) : dot u t*v.1 = dot v t*u.1 := by
    unfold dot
    linear_combination t.2 * he
  rw [← mul_le_mul_iff_of_pos_right hv,hh,hh,mul_le_mul_iff_of_pos_right hu]

theorem scoreEq {u v : VecZ} (hu : 0 < u.1) (hv : 0 < v.1) (h : tilt u = tilt v)
    {x y : VecZ} (hx : x ∈ gridBox a b) (hy : y ∈ gridBox a b) :
    score b u x.1 x.2 ≤ score b u y.1 y.2 ↔ score b v x.1 x.2 ≤ score b v y.1 y.2 := by
  rw [scoreLex hx hy,scoreLex hx hy,dotEq hu hv h x y,dotEq hu hv h y x]

theorem pos {c : OrderCode} (hc : c ∈ orderCodes a b) : 0 < c.1.1 := by
  simp only [orderCodes,directions,mem_product,mem_Icc] at hc
  omega

theorem orderEq {c t : OrderCode} (hc : c ∈ orderCodes a b) (ht : t ∈ orderCodes a b)
    (he : tilt c.1 = tilt t.1) (hf : c.2 = t.2) :
    (sortRun (gridBox a b) (surrogate b c)).out =
    (sortRun (gridBox a b) (surrogate b t)).out := by
  rw [(sortSpec _ _).1,(sortSpec _ _).1]
  let S := gridBox a b
  have hp (u : OrderCode) : (sortedByZ S (surrogate b u)).Perm S.toList := List.mergeSort_perm _ _
  have mem (u : OrderCode) (x : VecZ) (h : x ∈ sortedByZ S (surrogate b u)) : x ∈ S :=
    mem_toList.mp ((hp u).mem_iff.mp h)
  refine List.Perm.eq_of_pairwise (le:=fun x y => surrogate b c x ≤ surrogate b c y)
    (fun x y hx hy h g => Catalogue.keyInj (pos hc) (mem c x hx) (mem t y hy) (le_antisymm h g))
    (sortedProperties _ _).2.2 ?_ ((hp c).trans (hp t).symm)
  refine List.Pairwise.imp_of_mem ?_ (sortedProperties S (surrogate b t)).2.2
  intro x y hx hy
  have hm := mem t x hx
  have hn := mem t y hy
  simp only [surrogate,sortKey,hf]
  split
  · simp only [neg_le_neg_iff]
    exact (scoreEq (pos hc) (pos ht) he hn hm).mpr
  · exact (scoreEq (pos hc) (pos ht) he hm hn).mpr

theorem blockEq {c t : OrderCode} (z : Shape) (k : Key)
    (hc : c ∈ orderCodes (2^z.1) (2^z.2)) (ht : t ∈ orderCodes (2^z.1) (2^z.2))
    (he : tilt c.1 = tilt t.1) (hf : c.2 = t.2) :
    Box.rawBlock N z k c = Box.rawBlock N z k t := by
  simp only [Box.rawBlock,orderEq hc ht he hf]

