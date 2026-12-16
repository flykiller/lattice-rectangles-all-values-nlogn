import FastRegQuery
import FastRegEval
import FastRegPole
namespace Rectangles.Analysis.Digits.Fast.Regular
open Line Line.Fixed Safe Far Level Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k : ℕ} {w p : Bool}


def phaseLimit (N s i : ℕ) (u : ℤ) :=
  3*8*(Series.vector (Series.rawPhase N s (denominator N) i u)).bound

def limit (n N s m : ℕ) (p : Bool) (r : Row) (v : Array ℕ) :=
  let x := phaseLimit N s r.start r.base
  let y := phaseLimit N s r.step r.delta
  let u := (Interp.weight N p r.start).cap
  let t := (Interp.slopeZ N p r).cap
  total (fun j => 3*(3*m*(16*Short.radius N)^j)*innerLimit v x y u t j) n

theorem limitEq (n N s a b : ℕ) (p : Bool) (r : Row) (v : Array ℕ) (z : Fin n → VecZ) :
    (evaluate n N s p r v (build n N a b z)).cap = limit n N s (Interp.mass n z) p r v := by
  apply sumCap
  intro j hj
  simp only [Ball.product,innerCap,build,tabGet _ _ hj]
  rfl



def rowLimit (n N s m : ℕ) (p : Bool) : Single.Done → ℕ
  | .scalar _ => 0
  | .row r v _ => limit n N s m p r v

noncomputable def mass (N : ℕ) (w : Bool) := Interp.mass orders (samples N w)

theorem rowError (N s a : ℕ) (w p : Bool) (d : Single.Done) {M : ℕ}
    (hm : rowLimit orders N s (mass N w) p d ≤ M) :
    ‖Series.val (row orders N s w p (model N a w) d) - Single.value N s w p d‖ ≤
      (M:ℝ)*stepSize a := by
  cases d with
  | scalar x =>
    simp only [row,Single.value,sub_self,norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (small a)
  | row r v q =>
    have he := (polyValid N s a w p r v).error
    have hc : (evaluate orders N s p r v (model N a w)).cap ≤ M :=
      (limitEq ..).le.trans hm
    have hp := he.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (small a))
    rw [row,merge,Interp.Ball.plusEq]
    simp only [poleEq,Single.value,Interp.decodeRow,add_sub_add_left_eq_sub]
    exact hp

end Rectangles.Analysis.Digits.Fast.Regular
