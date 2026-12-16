import FastFieldCore
import FastFieldSum
namespace Rectangles.Analysis.Digits.Fast.Fields
open Line Line.Fixed Safe Far Level Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k : ℕ} {w p : Bool}

open Regular (natZ natValid sumZ sumValid powerZ powerValid)



theorem boxValid (N s a b : ℕ) (w p : Bool) (C : ChartZ) (v : Array AxisData) :
    let t := Line.angle N s
    let x := diffZ N (Nodal.offZ N t C)
    let y := diffZ N (Nodal.slZ N t C)
    let z := Nodal.scaleZ N t C
    Ball.Valid a (box orders Build.Q N s b w p C v (model N a w))
      (jointSum b v (weightZ N C p) w (growthR N) x y z) := by
  intro t x y z
  let T := model N a w
  let f := frame N s T C
  obtain ⟨hx,hy,hz,hi⟩ := frameValid N s a w C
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


theorem contributionValid (N s a : ℕ) (w p : Bool) (v : Option NearPacket) :
    Ball.Valid a (contribution orders Build.Q N s (Words.boxBits N) w p (model N a w) v)
      (Parts.pending N s w p v) := by
  have h : Ball.Valid a (natZ 0) 0 := by simpa using natValid a 0
  cases v with
  | none => exact h
  | some x =>
    cases x with
    | flat => exact h
    | box C v _ => exact boxValid N s a _ w p C v


theorem remainderValid (N s a : ℕ) (w p : Bool) (z : Parts.Side) :
    Ball.Valid a (remainder orders Build.Q N s (Words.boxBits N) w p (model N a w) z)
      (Parts.residual N s w p z) :=
  let h := contributionValid N s a w p
  ((h z.high).plus (h z.mid)).plus (h z.low)

end Rectangles.Analysis.Digits.Fast.Fields
