import FastPoleConvert
import FastSingleCore
import FastInterpRow
namespace Rectangles.Analysis.Digits.Fast.Interp
open Line Line.Fixed Safe Far Finset
open Series (asC Fraction)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s n k d b : ℕ}

open Nodal (orders)
open Level
variable {a c : ℕ} {w p : Bool}


noncomputable def decodeRow (N s : ℕ) (w p : Bool) : Answer → ℂ
  | .empty => 0
  | .one i => Nodal.targetRow N (Line.angle N s) w p i
  | .row r powers q =>
    let x := Nodal.α N (Line.angle N s) r
    let y := Nodal.β N (Line.angle N s) r
    smooth w 0 * Series.val q.1 + deriv (smooth w) 0 * Series.val q.2 +
      polyResult N w x y (wt N p r.start) (Line.slope N p r) powers

theorem decoded (N s a c : ℕ) (w p : Bool) (u : Bank orders) (z : RowOutput) :
    decodeRow N s w p (convertRow orders id N s a (Words.rowBits N) c p u z) =
      rowValue N s a c w p u z := by cases z <;> rfl

def sideLimit (n : ℕ) (h : Fin n → Fin orders) (N : ℕ) (p : Bool) : Input → ℕ
  | none => 0
  | some (_,z) =>
    let f := rowLimit n h N p
    max (max (f z.high) (f z.mid)) (max (f z.low) (f z.tail))

noncomputable def decode (N s k e : ℕ) (w p : Bool) : Output → ℂ
  | none => 0
  | some (z,l,m,t,v) =>
    let f := decodeRow N s w p
    (core N s k w p z.high + f l) +
    (core N s k w p z.mid + f m) +
    (core N s k w p z.low + f t) +
    (leafCore N s e p z.tail + f v)

theorem sideError (N s k e a c : ℕ) (w p : Bool) (v : Input) {M : ℕ}
    (hm : sideLimit orders id N p v ≤ M) :
    let u := prepare orders N a
    let z := convertSide orders id N s a (Words.rowBits N) c p u v
    ‖decode N s k e w p z - servedValue N s k e c w p v‖ ≤ 4*(24*((M:ℝ)*stepSize a)) := by
  cases v with
  | none =>
    simp only [convertSide,decode,servedValue,sub_self,norm_zero]
    unfold stepSize
    positivity
  | some z =>
    rcases z with ⟨t,z⟩
    simp only [sideLimit,max_le_iff] at hm
    have h := rowError (M:=M) N s a c w p
    have hu := shifted (core N s k w p t.high) (h _ hm.1.1)
    have hv := shifted (core N s k w p t.mid) (h _ hm.1.2)
    have hl := shifted (core N s k w p t.low) (h _ hm.2.1)
    have ht := shifted (leafCore N s e p t.tail) (h _ hm.2.2)
    simp only [convertSide,decode,servedValue,decoded]
    exact (sumPair (sumPair (sumPair hu hv) hl) ht).trans_eq (by ring)

end Rectangles.Analysis.Digits.Fast.Interp
