import MatrixWeight

namespace Rectangles.Analysis.Digits.Fast.Catalogue.Mass
open Line Finset Polynomial
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

noncomputable def factor (i t : Transfer.I) : ℚ[X] :=
  if t ≠ i then linear t else 1

noncomputable def poly (i : Transfer.I) : ℚ[X] :=
  ∏ t, factor i t

def rest (j : J) : Finset J := univ.erase j

theorem cards (j : J) : (rest j).card = 46 := by
  simp [rest, J]

theorem pairedEq (j t : J) (p b : Bool) :
    paired t p = paired j b ↔ t = j ∧ p = b := by
  change index (t,p) = index (j,b) ↔ _
  rw [index.injective.eq_iff,Prod.mk.injEq]

theorem signed (t : J) (b : Bool) :
    |(node (paired t b):ℚ)| = (radius t:ℚ) := by
  cases b <;> simp [(symmetric t).1,(symmetric t).2]

theorem square (t : J) (b : Bool) :
    (node (paired t b):ℚ)^2 = (radius t:ℚ)^2 := by
  rw [← sq_abs, signed]

theorem pairSelf (t : J) (b : Bool) :
    factor (paired t b) (paired t true) * factor (paired t b) (paired t false) =
    last (node (paired t b)) := by
  cases b <;> simp [factor, ne_eq,pairedEq,linear,last,(symmetric t).1,(symmetric t).2,
    base,sub_eq_add_neg]

theorem pairDiff {t j : J} (h : t ≠ j) (b : Bool) :
    factor (paired j b) (paired t true) * factor (paired j b) (paired t false) =
    C (-1:ℚ) * alt t := by
  simp [factor,ne_eq,pairedEq,h,linear,alt,(symmetric t).1,(symmetric t).2,base]
  ring

theorem shape (j : J) (b : Bool) :
    poly (paired j b) =
    C ((-1:ℚ)^46) * (last (node (paired j b)) * ∏ t ∈ rest j, alt t) := by
  rw [poly,splitProd, ← Finset.mul_prod_erase _ _ (mem_univ j), pairSelf]
  have he : ∏ t ∈ rest j,
      factor (paired j b) (paired t true) * factor (paired j b) (paired t false) =
      ∏ t ∈ rest j, C (-1:ℚ) * alt t := by
    exact prod_congr rfl fun t ht => pairDiff (mem_erase.mp ht).1 b
  rw [show univ.erase j = rest j by rfl,he,prod_mul_distrib,prod_const,cards,map_pow]
  ac_rfl

theorem polyDen (i : Transfer.I) :
    (den i:ℚ) = eval ((node i:ℚ)/base) (poly i) := by
  rw [den,Fin.prod_ofFn,Int.cast_prod,poly,eval_prod]
  apply prod_congr rfl
  intro t _
  unfold factor
  split
  · simp [linear,base]
    ring
  · simp
end Rectangles.Analysis.Digits.Fast.Catalogue.Mass
