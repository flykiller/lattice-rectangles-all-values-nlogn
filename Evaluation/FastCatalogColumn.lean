import FastCatalogNodes
namespace Rectangles.Analysis.Digits.Fast.Catalogue
open Line Line.Fixed Safe Far Finset
open Nodal (orders)
open Series (Fraction asC)
open Parts (plus plusEq timesQ timesQEq minus minusEq integer integerEq dyadic dyadicEq powerQ powerQEq)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k m q : ℕ}


open Polynomial
open Transfer (I)

-- A full column has degree 93. All updates share a single denominator.
def node (i : I) := (abscissae.getD i.val 0:ℤ)-524288

theorem nodeEq (i : I) : Transfer.points i = (node i:ℚ)/524288 := by
  simp only [Transfer.points,node,abscissaEq,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]
  ring

def shift (v : Array ℤ) : ℕ → ℤ
  | 0 => 0
  | j+1 => v.getD j 0

def update (v : Array ℤ) (x : ℤ) : Array ℤ :=
  Array.ofFn fun j : I => 524288*shift v j.val - x*v.getD j.val 0

def numerators (i : I) : List I → Array ℤ
  | [] => #[1]
  | j :: l =>
    let v := numerators i l
    if j ≠ i then update v (node j) else v

noncomputable def linear (j : I) : ℚ[X] :=
  C 524288 * Polynomial.X - C (node j:ℚ)

theorem updateEq {v : Array ℤ} {P : ℚ[X]}
    (hv : ∀ j : I, (v.getD j.val 0:ℚ) = P.coeff j.val) (x j : I) :
    ((update v (node x)).getD j.val 0:ℚ) = (linear x * P).coeff j.val := by
  have hs : (shift v j.val:ℚ) = (Polynomial.X*P).coeff j.val := by
    rcases j with ⟨_|r,h⟩
    · simp [shift]
    · change ((v.getD r 0):ℚ) = (Polynomial.X*P).coeff (r+1)
      rw [coeff_X_mul]
      exact hv ⟨r,by omega⟩
  rw [update,tabGet _ _ j.isLt,linear,sub_mul,mul_assoc,coeff_sub,coeff_C_mul,coeff_C_mul]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat,hs,hv]

theorem numsEq (i : I) (l : List I) (j : I) :
    ((numerators i l).getD j.val 0:ℚ) =
    ((l.map fun x => if x ≠ i then linear x else 1).prod).coeff j.val := by
  induction l generalizing j with
  | nil =>
    rcases j with ⟨_|r,h⟩
    · simp [numerators,Array.getD]
    · simp [numerators,Array.getD,coeff_one]
  | cons x l ih =>
    rw [numerators,List.map_cons,List.prod_cons]
    split
    · exact updateEq ih x j
    · rw [one_mul]
      exact ih j

def den (i : I) :=
  (List.ofFn fun j : I => if j ≠ i then node i - node j else 1).prod

def column (i : I) := (numerators i (List.ofFn id),den i)
def ratio (v : Array ℤ × ℤ) (j : I) : ℚ := (v.1.getD j.val 0:ℚ) / v.2

theorem columnEq (i j : I) : ratio (column i) j = Transfer.entry j.val i := by
  have he (x : I) :
      Lagrange.basisDivisor (Transfer.points i) (Transfer.points x) =
      C (((node i:ℚ)-node x)⁻¹) * linear x := by
    rw [Lagrange.basisDivisor,nodeEq,nodeEq,← sub_div,inv_div,linear,
      mul_sub,mul_sub,← mul_assoc,← map_mul,← map_mul,← map_mul]
    apply congrArg₂ (· - ·)
    · apply congrArg (· * Polynomial.X)
      apply congrArg C
      ring
    · apply congrArg C
      ring
  simp only [ratio,column,numsEq,List.map_ofFn,Function.comp_def,id_eq,Fin.prod_ofFn,
    ← Finset.prod_filter,Finset.filter_ne',den,Int.cast_prod,Int.cast_sub,Transfer.entry,
    Lagrange.basis,he,Finset.prod_mul_distrib,← map_prod,← Finset.prod_inv_distrib,coeff_C_mul,
    div_eq_mul_inv]
  ring

