import MatrixFactors

namespace Rectangles.Analysis.Digits.Fast.Catalogue.Mass
open Line Finset Polynomial
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem entry (i k : Transfer.I) :
    atEntry columns k.val i = (poly i).coeff k.val / (den i:ℚ) := by
  rw [atEntryEq, ← columnEq i k, ratio,column]
  simp only [numsEq,List.map_ofFn,Function.comp_def,id_eq,Fin.prod_ofFn,poly,factor]

theorem columnMass (j : J) (b : Bool) :
    (∑ k : Transfer.I, |atEntry columns k.val (paired j b)|) =
      (num (radius j):ℚ) / div (radius j) := by
  simp only [entry, abs_div, denom, ← Finset.sum_div]
  congr 1
  rw [shape]
  simp only [coeff_C_mul,abs_mul,abs_neg_one_pow,one_mul]
  let x := (node (paired j b):ℚ)
  rw [Fin.sum_univ_eq_sum_range
       (fun i => |(last x * ∏ t ∈ rest j, alt t).coeff i|) 94,
     weight _ (by rw [cards]; decide),numCast]
  rw [show |x| = _ from signed j b]

theorem totalMass :
    massQ columns =
      2 * ∑ j : J, ((num (radius j):ℚ) / div (radius j)) := by
  simp only [massQ, Fin.sum_ofFn]
  rw [splitSum]
  simp only [columnMass, sum_add_distrib, two_mul]
end Rectangles.Analysis.Digits.Fast.Catalogue.Mass
