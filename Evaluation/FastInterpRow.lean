import FastPoleConvert
import FastInterpPacket
namespace Rectangles.Analysis.Digits.Fast.Interp
open Line Line.Fixed Safe Far Finset
open Series (asC Fraction)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s n k d b : ℕ}

open Nodal (orders)
open Level
variable {a c : ℕ} {w p : Bool}


-- This scan uses input integers only. It never evaluates roots, pi, or a polynomial.
def packetLimit (n : ℕ) (h : Fin n → Fin orders) (N d : ℕ) (p : Bool)
    (r : Row) (v : Series.Packet) : ℕ :=
  let x := (weight N p (Line.index r v.key.atTerm)).cap
  let y := (slopeZ N p r).cap
  let f := fun z : Words.Vector => charge n (fun i => z (h i))
  let t := fun z : Series.Tail => 3*x*f z.plain + 3*y*f z.weighted
  let m := denominator N
  let scale := 3*((Center.size N m * 1)^d+1)*1
  3*scale*t v.left + (Series.vector v.term).bound + 3*scale*t v.right

theorem limitEq (n : ℕ) (h : Fin n → Fin orders) (N s d a b c : ℕ) (p : Bool)
    (u : Bank n) (r : Row) (v : Series.Packet) :
    (packet n h N s d a b c p u r v).cap = packetLimit n h N d p r v := rfl

def rowLimit (n : ℕ) (h : Fin n → Fin orders) (N : ℕ) (p : Bool) : RowOutput → ℕ
  | .row r v => max (packetLimit n h N 2 p r v.second) (packetLimit n h N 1 p r v.first)
  | _ => 0

noncomputable def rowValue (N s a c : ℕ) (w p : Bool) (u : Bank orders) : RowOutput → ℂ
  | .empty => 0
  | .one i => Nodal.targetRow N (Line.angle N s) w p i
  | .row r v =>
    let q := both orders id N s a (Words.rowBits N) c p u r v
    let x := Nodal.α N (Line.angle N s) r
    let y := Nodal.β N (Line.angle N s) r
    smooth w 0 * Series.val q.1 + deriv (smooth w) 0 * Series.val q.2 +
      polyResult N w x y (wt N p r.start) (Line.slope N p r) v.powers

theorem rowError (N s a c : ℕ) (w p : Bool) (z : RowOutput) {M : ℕ}
    (hm : rowLimit orders id N p z ≤ M) :
    ‖rowValue N s a c w p (prepare orders N a) z - evaluated N s c w p z‖ ≤
      24*((M:ℝ)*stepSize a) := by
  cases z with
  | empty | one =>
    simp only [rowValue,evaluated,sub_self,norm_zero]
    unfold stepSize
    positivity
  | row r v =>
    have h (d : ℕ) (hd : d = 1 ∨ d = 2) (t : Series.Packet)
        (ht : packetLimit orders id N d p r t ≤ M) :=
      (packetValid N s a c p r hd t).error.trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((limitEq ..).le.trans ht)) (small a))
    exact Series.joinError w _ _ _ _ _ (h 2 (Or.inr rfl) v.second ((le_max_left _ _).trans hm))
      (h 1 (Or.inl rfl) v.first ((le_max_right _ _).trans hm))

end Rectangles.Analysis.Digits.Fast.Interp
