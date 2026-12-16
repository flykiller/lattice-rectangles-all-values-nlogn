import FastCellFragment

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

namespace Cells
open Line
variable {ι : Type} (V : ι → ℤ)

namespace Formula
variable (x y : Formula ι)

def larger (x y : Formula ι) := x + clamp (y-x)
def smaller (x y : Formula ι) := x - clamp (x-y)
def magnitude (x : Formula ι) := larger x (0-x)

@[simp] theorem evalLarger : eval V (larger x y) = max (eval V x) (eval V y) := by
  rw [larger,evalPlus,evalClamp,evalMinus]
  omega

@[simp] theorem evalSmaller : eval V (smaller x y) = min (eval V x) (eval V y) := by
  rw [smaller,evalMinus,evalClamp,evalMinus]
  omega

@[simp] theorem evalMagnitude : eval V (magnitude x) = |eval V x| := by
  rw [magnitude,evalLarger,evalMinus,evalZero,zero_sub,abs_eq_max_neg]

@[simp] theorem validLarger : valid V (larger x y) ↔ valid V x ∧ valid V y := by
  simp only [larger,validPlus,validClamp,validMinus]
  tauto

@[simp] theorem validSmaller : valid V (smaller x y) ↔ valid V x ∧ valid V y := by
  simp only [smaller,validMinus,validClamp]
  tauto

@[simp] theorem validMagnitude : valid V (magnitude x) ↔ valid V x := by simp [magnitude]

end Formula

open Series
abbrev PairTerm (ι : Type) := Formula ι × Formula ι

def ratioTerms (u v : PairTerm ι) : List (Formula ι) :=
  [u.1*v.1+u.2*v.2,u.2*v.1-u.1*v.2,v.1*v.1+v.2*v.2]

def fields (f : Fraction) := [f.re,f.im,f.den]

def pairEval (V : ι → ℤ) (u : PairTerm ι) : VecZ :=
  (u.1.eval V,u.2.eval V)

theorem ratioEval (u v : PairTerm ι) :
    (ratioTerms u v).map (Formula.eval V) =
      fields (Series.ratioZ (pairEval V u) (pairEval V v)) := by
  simp [ratioTerms,fields,Series.ratioZ,pairEval,pow_two]

theorem ratioValid (u v : PairTerm ι) (h1 : u.1.valid V) (h2 : u.2.valid V)
    (h3 : v.1.valid V) (h4 : v.2.valid V) :
    Batch.valid V (ratioTerms u v) := by
  simp [Batch.valid,ratioTerms,h1,h2,h3,h4]

end Cells
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
