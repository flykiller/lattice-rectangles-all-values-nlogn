import FastEvalLeaf
namespace Rectangles.Analysis.Digits.Fast.NodeEval
open Line Line.Fixed Safe Far Level Transfer Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
variable {N s b l r i m a d : ℕ} {w p : Bool}

open Fields
def factorQ (N m : ℕ) :=
  divide (mul (num 2) Series.piCode) (9*denominator N*m)

theorem factorGood (N : ℕ) (hm : 0 < m) :
    Good (factorQ N m) (Series.factor N m:ℂ) := by
  have hg : 0 < denominator N := by unfold denominator; positivity
  have h := ((goodNum 2).product Series.piGood).divideNat
    (show 0 < 9*denominator N*m by positivity)
  have he : denominator N = grid N := rfl
  simpa [factorQ,Series.factor,he] using h

def scaleQ (N m a : ℕ) : Ball :=
  ⟨Transfer.ratio a 1 ((factorQ N m).eval a),8⟩

theorem scaleQValid (N a : ℕ) (hm : 0 < m) :
    Ball.Valid a (scaleQ N m a) (Series.factor N m:ℂ) := by
  constructor
  · exact (factorGood N hm).bounded
  · simp only [scaleQ,Transfer.ratioEq,Nat.cast_one,div_one]
    exact ((factorGood N hm).accurate a).trans (le_mul_of_one_le_left (small _) (by norm_num))

def frameQ (N s m a : ℕ) (C : ChartZ) : Frame :=
  let v := Box.axisA N s m C
  ⟨offset N (Box.axis N s m C.o.1 C.o.2 1) v,
    offset N (Box.axis N s m C.s.b C.k C.s.B) v,
    (Interp.Ball.product (scaleQ N m a) (vec v)),(Interp.scaleBall N m a 1 (Center.prepare N m a)).product (Interp.recipZ v)⟩

theorem frameQValid (N s a : ℕ) (hm : 0 < m) (C : ChartZ) :
    let t := ((s:ℝ)/m)
    let f := frameQ N s m a C
    Ball.Valid a f.x (diffZ N (Nodal.offZ N t C)) ∧
    Ball.Valid a f.y (diffZ N (Nodal.slZ N t C)) ∧
    Ball.Valid a f.z (Nodal.scaleZ N t C) ∧ Ball.Valid a f.inv (Nodal.scaleZ N t C)⁻¹ := by
  have hf : (Series.factor N m:ℂ) ≠ 0 := by exact_mod_cast (Box.factorPos N hm).ne'
  have hu := Box.axisEq N s hm C.o.1 C.o.2 1
  rw [Nat.cast_one,mul_one] at hu
  have he : ((s:ℝ)/m) = ((s:ℤ):ℝ)/m := by rw [Int.cast_natCast]
  have hi := Interp.scaleValid N m a (d:=1) (Or.inl rfl)
  rw [pow_one] at hi
  simp only [he,Nodal.offZ,Nodal.slZ,Nodal.scaleZ,hu,Box.axisEq N s hm,
    mul_div_mul_left _ _ hf,mul_inv]
  exact ⟨offsetValid ..,offsetValid ..,(scaleQValid N a hm).product (vecValid _ _),
    hi.product (Interp.recipValid _ _)⟩

def boxQ (n q N s m a b : ℕ) (w p : Bool) (C : ChartZ) (v : Array AxisData) (T : Fields.Bank) :=
  let f := frameQ N s m a C
  let g := fun l => axis n q N b w p C v l f T
  ((g 0).plus (g 1)).plus (g 2)

theorem boxQValid (N s a b : ℕ) (hm : 0 < m) (w p : Bool) (C : ChartZ) (v : Array AxisData) :
    let t := ((s:ℝ)/m)
    let x := diffZ N (Nodal.offZ N t C)
    let y := diffZ N (Nodal.slZ N t C)
    let z := Nodal.scaleZ N t C
    Ball.Valid a (boxQ orders Build.Q N s m a b w p C v (model N a w))
      (jointSum b v (weightZ N C p) w (growthR N) x y z) := by
  intro t x y z
  let T := model N a w
  let f := frameQ N s m a C
  obtain ⟨hx,hy,hz,hi⟩ := frameQValid N s a hm C
  have h (l : Fin 3) : Ball.Valid a (axis orders Build.Q N b w p C v l f T)
      (weightZ N C p l * (smooth w 0 * poleSum b v l x y z 1 +
        deriv (smooth w) 0 * poleSum b v l x y z 0 +
        regularSum b v l x y z (Nodal.regular w (growthR N)))) := by
    apply (weightValid _ _ _ _ _).product
    apply Interp.Ball.Valid.plus _ (regularValid N b w v l hx hy hz)
    have h1 := polesValid b v l 1 hx hy hi
    have h0 := (polesValid b v l 0 hx hy hi).neg
    cases w
    · simp only [Regular.atZero,Bool.false_eq_true,ite_false,Regular.geomDeriv,zero_mul,neg_mul,
        one_mul,zero_add]
      exact h0
    · simp only [Regular.atZero,ite_true,Regular.oddDeriv,zero_mul,one_mul,add_zero]
      exact h1
  rw [jointSum,Fin.sum_univ_three]
  exact ((h 0).plus (h 1)).plus (h 2)


