import FastCatalogFrame
namespace Rectangles.Analysis.Digits.Fast.Catalogue
open Line Line.Fixed Safe Far Finset
open Nodal (orders)
open Series (Fraction asC)
open Parts (plus plusEq timesQ timesQEq minus minusEq integer integerEq dyadic dyadicEq powerQ powerQEq)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k m q : ℕ}


open Build
def weights (n q : ℕ) := Array.ofFn (weight n q)

def masked (N : ℕ) (u : Fraction) (a : Fin 3) (x : VecZ) :=
  if retained N u then integer (![1,x.1,x.2] a) else integer 0

theorem maskedEq (N : ℕ) (z : Shape) (k : Key) (a : Fin 3) (x : VecZ) :
    Series.val (masked N (value N z k x) a x) = Line.guarded (Build.frame N z k) (axesZ a) x := by
  classical
  have he : retained N (value N z k x) = true ↔ (Build.frame N z k).keep x := by
    rw [retainedEq,valueEq]
    rfl
  by_cases h : (Build.frame N z k).keep x
  · rw [masked,ite_eq_left (he.mpr h),integerEq,Line.guarded,ite_eq_left h]
    fin_cases a <;> simp [axesZ,oneZ]
  · rw [masked,ite_eq_right (mt he.mp h),integerEq,Line.guarded,ite_eq_right h,Int.cast_zero]

def field (n q N : ℕ) (W : Array ℕ) (z : Shape) (k : Key)
    (t : Fin (numFields q n)) (x : VecZ) :=
  let u := value N z k x
  let v := coord z.2 x.2
  let p := (Build.code q n).symm t
  let g := masked N u p.1 x
  match p.2 with
  | .inl (e,i,j) =>
    timesQ (timesQ g (rounded n N (W.getD e.val 0) (powerQ u (e.val+1+i.val))))
      (powerQ v (i.val-j.val))
  | .inr (i,j,r) =>
    timesQ (timesQ g (powerQ u (i.val-j.val))) (powerQ v (j.val-r.val))

theorem fieldEq (n q N : ℕ) (hn : n = orders) (hq : q = Q) (z : Shape) (k : Key)
    (t : Fin (numFields q n)) (x : VecZ) :
    Series.val (field n q N (weights n q) z k t x) =
    fields q n (growthR N) (Build.frame N z k) t x := by
  have he (f : Fraction) (e : Fin 2) :
      Series.val (rounded n N ((weights n q).getD e.val 0) f) =
      Nodal.reciprocal (growthR N) (Nodal.mass (Nodal.inversePoly (e.val+1)) (6*Nodal.orders) + 1)
        (Series.val f) := by
    have hm : (weights n q).getD e.val 0 = weight n q e := tabGet _ _ e.isLt
    rw [hm,hn,roundedEq,weightEq,hq]
  have hu : (Build.frame N z k).u x = 1 := rfl
  have hv : (Build.frame N z k).v x = (((x.2:ℝ)/(2^z.2:ℕ):ℝ):ℂ) := rfl
  unfold field fields
  generalize (Build.code q n).symm t = p
  rcases p with ⟨a,⟨e,i,j⟩|⟨i,j,r⟩⟩
  · simp only [Build.raw,timesQEq,maskedEq,he,powerQEq,coordEq,valueEq,
      Nodal.factor,hu,hv,one_pow,mul_one]
  · simp only [Build.raw,timesQEq,maskedEq,powerQEq,coordEq,valueEq,hu,hv,one_pow,mul_one]
