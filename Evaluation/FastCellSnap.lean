import FastCellExtra

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N : ℕ} 

namespace Cells
open Line Line.Fixed Series
variable {ι : Type} {V : ι → ℤ} {u v : PairTerm ι} {d : Formula ι}

def pairValid (V : ι → ℤ) (u : PairTerm ι) := u.1.valid V ∧ u.2.valid V

def choose (b x y : Formula ι) := y+b*(x-y)

def switchPair (b : Formula ι) (u v : PairTerm ι) : PairTerm ι :=
  (choose b u.1 v.1,choose b u.2 v.2)

theorem switchEval {p : Prop} [Decidable p] (h : d.eval V = if p then 1 else 0)
    (u v : PairTerm ι) :
    pairEval V (switchPair d u v) = if p then pairEval V u else pairEval V v := by
  by_cases hp : p <;> simp [switchPair,pairEval,choose,h,hp]

theorem switchValid (hd : d.valid V) (hu : pairValid V u) (hv : pairValid V v) :
    pairValid V (switchPair d u v) := by
  simp [switchPair,pairValid,choose,hu.1,hu.2,hv.1,hv.2,hd]

def snapTerms (d : Formula ι) (u v : PairTerm ι) : PairTerm ι :=
  let q := v.1*v.1+v.2*v.2
  (Formula.round ((u.1*v.1+u.2*v.2)*d) q,Formula.round ((u.2*v.1-u.1*v.2)*d) q)

theorem squarePos {v : VecZ} (h : v ≠ 0) : 0 < v.1*v.1 + v.2*v.2 := by
  by_cases hx : v.1 = 0
  · have hy : v.2 ≠ 0 := fun hy ↦ h (Prod.ext hx hy)
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hy)
  exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hx) (mul_self_nonneg _)

theorem snapEval (hd : d.eval V = 2^Box.bits N) (hn : pairEval V v ≠ 0) (u : PairTerm ι) :
    pairEval V (snapTerms d u v) = Box.snap N (pairEval V u) (pairEval V v) := by
  have hp := squarePos hn
  simp only [pairEval] at hp
  simp [snapTerms,pairEval,Box.snap,Series.ratioZ,pow_two,hd,hp.ne']

theorem snapValid (hd : d.valid V) (hu : pairValid V u) (hv : pairValid V v)
    (hn : pairEval V v ≠ 0) : pairValid V (snapTerms d u v) := by
  have hp := squarePos hn
  simp only [pairEval] at hp
  simp [snapTerms,pairValid,hu.1,hu.2,hv.1,hv.2,hd,hp]

end Cells
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
