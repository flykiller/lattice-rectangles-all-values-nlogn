import FastEvalBox
import FastEvalPacket
import FastEvalOne
namespace Rectangles.Analysis.Digits.Fast.NodeEval
open Line Line.Fixed Safe Far Level Transfer Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
variable {N s b l r i m a d n q c t k : ℕ} {w p : Bool}


open Regular
def phaseQ (N s m i a : ℕ) (u : ℤ) :=
  (scaleQ N m a).product (Interp.exactZ 0 (Series.rawPhase N s m i u))

theorem phaseQValid (N s a i : ℕ) (hm : 0 < m) (u : ℤ) :
    Ball.Valid a (phaseQ N s m i a u) (Nodal.phaseAt N ((s:ℝ)/m) i u) := by
  have he := Series.rawPhaseEq N s hm i u
  rw [Int.cast_natCast] at he
  rw [he]
  have h := (scaleQValid N a hm).product (Interp.exactValid a 0 (Series.rawPhase N s m i u))
  rw [Center.scaleCast,pow_zero,div_one] at h
  exact h

def polyQ (n N s m a : ℕ) (p : Bool) (r : Row) (v : Array ℕ) (T : Regular.Bank) :=
  let x := phaseQ N s m r.start a r.base
  let y := phaseQ N s m r.step a r.delta
  let u := Interp.weight N p r.start
  let t := Interp.slopeZ N p r
  sumZ (fun j => (T.data.getD j (natZ 0)).product (innerZ v x y u t j)) n

theorem polyQValid (N s a : ℕ) (hm : 0 < m) (w p : Bool) (r : Row) (v : Array ℕ) :
    Ball.Valid a (polyQ orders N s m a p r v (Regular.model N a w))
      (polyResult N w (Nodal.α N ((s:ℝ)/m) r) (Nodal.β N ((s:ℝ)/m) r)
        (wt N p r.start) (Line.slope N p r) v) := by
  rw [Regular.polyEq]
  apply sumValid
  intro j hj
  have hu : Ball.Valid a (Interp.weight N p r.start) (wt N p r.start) := by
    simpa [Line.index] using Interp.weightValid a N p r 0
  exact (Regular.readValid N a w hj).product (innerValid v j (phaseQValid N s a _ hm _)
    (phaseQValid N s a _ hm _) hu (Interp.slopeValid a N p r))

def phaseSize (N s m i : ℕ) (u : ℤ) :=
  3*8*(Series.vector (Series.rawPhase N s m i u)).bound

def polyLimit (n N s m z : ℕ) (p : Bool) (r : Row) (v : Array ℕ) :=
  let x := phaseSize N s m r.start r.base
  let y := phaseSize N s m r.step r.delta
  let u := (Interp.weight N p r.start).cap
  let t := (Interp.slopeZ N p r).cap
  Regular.total (fun j => 3*(3*z*(16*Short.radius N)^j)*innerLimit v x y u t j) n

theorem polyCap (n N s m a b : ℕ) (p : Bool) (r : Row) (v : Array ℕ) (z : Fin n → VecZ) :
    (polyQ n N s m a p r v (Regular.build n N a b z)).cap =
      polyLimit n N s m (Interp.mass n z) p r v := by
  apply sumCap
  intro j hj
  simp only [Ball.product,innerCap,Regular.build,tabGet _ _ hj]
  rfl

section BoxCap
open Fields
def qLimit (n q N s d m : ℕ) (w p : Bool) (C : ChartZ) (v : Array AxisData) :=
  let u := Box.axisA N s d C
  let x := (offset N (Box.axis N s d C.o.1 C.o.2 1) u).cap
  let y := (offset N (Box.axis N s d C.s.b C.k C.s.B) u).cap
  let z := 3*8*(vec u).cap
  let r := 3*((Center.size N d*1)^1+1)*1
  let g := fun l =>
    let t := if w then polesLimit n q v l x y r 1 else polesLimit n q v l x y r 0
    3*(Fields.weights N C p l).cap*(t + regularLimit n N m v l x y z)
  g 0+g 1+g 2

theorem boxQCap (n q N s d a b h : ℕ) (w p : Bool) (C : ChartZ) (v : Array AxisData)
    (u : Fin n → VecZ) :
    (boxQ n q N s d a b w p C v (Fields.build n N a h u)).cap =
      qLimit n q N s d (Interp.mass n u) w p C v := by
  cases w <;> simp only [boxQ,axis,Interp.Ball.plus,Interp.Ball.product,Interp.Ball.neg,
    Bool.false_eq_true,ite_false,ite_true,polesCap,Fields.regularCap] <;> rfl


end BoxCap

