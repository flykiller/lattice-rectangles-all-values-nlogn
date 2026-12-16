import FastSeedBank
import FastFieldCore
import FastFieldCoeff
namespace Rectangles.Analysis.Digits.Fast.Fields
open Line Line.Fixed Safe Far Level Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k : ℕ} {w p : Bool}

open Regular (natZ natValid sumZ sumValid powerZ powerValid)

theorem vecValid (a : ℕ) (u : VecZ) : Ball.Valid a (vec u) (asC u) := by
  simpa only [Center.scaleCast,pow_zero,div_one] using! Interp.exactValid a 0 u

theorem signedValid (a : ℕ) (i : ℤ) : Ball.Valid a (signed i) (i:ℂ) := by
  rw [show (i:ℂ) = asC (i,0) by apply Complex.ext <;> simp [asC]]
  exact vecValid _ _


theorem offsetValid (N a : ℕ) (u v : VecZ) :
    Ball.Valid a (offset N u v) (diffZ N (asC u/asC v)) := by
  have he (z : VecZ) : unpack (Box.bits N) z = unpackZ N z := by
    simp [unpack,unpackZ,Words.stepEq,show Box.bits N = Words.digits N from rfl,div_eq_mul_inv]
  have h := ((vecValid a u).product (Interp.recipValid a v)).plus
    (Interp.exactValid a (Box.bits N) (Box.snap N u v)).neg
  rw [← div_eq_mul_inv,he,Box.snapEq,← sub_eq_add_neg] at h
  rw [offset,Box.snapEq]
  exact h


theorem weightValid (N a : ℕ) (C : ChartZ) (p : Bool) (j : Fin 3) :
    Ball.Valid a (weights N C p j) (weightZ N C p j) := by
  have hr (x : ℤ) : Ball.Valid a ((signed x).product (Interp.rational 1 N.sqrt))
      ((x:ℂ)/N.sqrt) := by
    simpa [div_eq_mul_inv] using (signedValid a x).product (Interp.rationalValid a 1 N.sqrt)
  cases p
  · fin_cases j <;> simp [weights,weightZ] <;> first | simpa using natValid a 1 | simpa using natValid a 0
  · fin_cases j <;> simp [weights,weightZ] <;> apply hr



noncomputable def model (N a : ℕ) (w : Bool) :=
  build orders N a (Regular.sampleBits N) (Regular.samples N w)



theorem frameValid (N s a : ℕ) (w : Bool) (C : ChartZ) :
    let t := Line.angle N s
    let f := frame N s (model N a w) C
    Ball.Valid a f.x (diffZ N (Nodal.offZ N t C)) ∧
    Ball.Valid a f.y (diffZ N (Nodal.slZ N t C)) ∧
    Ball.Valid a f.z (Nodal.scaleZ N t C) ∧ Ball.Valid a f.inv (Nodal.scaleZ N t C)⁻¹ := by
  let m := denominator N
  have hm : 0 < m := by unfold m denominator; positivity
  have hf : (Series.factor N m:ℂ) ≠ 0 := by exact_mod_cast (Box.factorPos N hm).ne'
  have hu := Box.axisEq N s hm C.o.1 C.o.2 1
  rw [Nat.cast_one,mul_one] at hu
  have he : Line.angle N s = ((s:ℤ):ℝ)/m := by rw [Int.cast_natCast]; rfl
  have hi := Interp.scaleValid N m a (d:=1) (Or.inl rfl)
  rw [pow_one] at hi
  simp only [he,Nodal.offZ,Nodal.slZ,Nodal.scaleZ,hu,Box.axisEq N s hm,
    mul_div_mul_left _ _ hf,mul_inv]
  exact ⟨offsetValid ..,offsetValid ..,(Regular.scaleValid N a w).product (vecValid _ _),
    hi.product (Interp.recipValid _ _)⟩

end Rectangles.Analysis.Digits.Fast.Fields
