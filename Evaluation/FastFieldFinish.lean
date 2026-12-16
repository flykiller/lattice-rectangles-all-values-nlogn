import FastFieldCore
import FastFieldBudget
namespace Rectangles.Analysis.Digits.Fast.Fields
open Line Line.Fixed Safe Far Level Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k : ℕ} {w p : Bool}

open Regular (natZ natValid sumZ sumValid powerZ powerValid)

def nearLimit (n q N s m : ℕ) (w p : Bool) : Option NearPacket → ℕ
  | some (.box C v _) => boxLimit n q N s m w p C v
  | _ => 0

def sideLimit (n q N s m : ℕ) (w p : Bool) (z : Parts.Side) :=
  let f := nearLimit n q N s m w p
  f z.high + f z.mid + f z.low

theorem nearCapEq (n q N s a b h : ℕ) (w p : Bool) (u : Fin n → VecZ) (v : Option NearPacket) :
    (contribution n q N s b w p (build n N a h u) v).cap =
      nearLimit n q N s (Interp.mass n u) w p v := by
  cases v with
  | none => rfl
  | some x =>
    cases x with
    | flat => rfl
    | box => exact boxCap ..

theorem sideCap (n q N s a b h : ℕ) (w p : Bool) (u : Fin n → VecZ) (z : Parts.Side) :
    (remainder n q N s b w p (build n N a h u) z).cap =
      sideLimit n q N s (Interp.mass n u) w p z := by
  simp only [remainder,sideLimit,Interp.Ball.plus,nearCapEq]



def budget (n q N s m : ℕ) (w p : Bool) (v : Parts.Side × Parts.Side) :=
  sideLimit n q N s m w p v.1 + sideLimit n q N s m w p v.2

def run (n q N s b c h : ℕ) (w p : Bool) (u : Fin n → VecZ) (v : Parts.Side × Parts.Side) :=
  let a := c + extra (budget n q N s (Interp.mass n u) w p v)
  runWith n q N s b w p (build n N a h u) v

theorem sideError (N s a : ℕ) (w p : Bool) (z : Parts.Side) :
    let M := sideLimit orders Build.Q N s (Regular.mass N w) w p z
    let x := finish orders Build.Q N s (Words.boxBits N) w p (model N a w) z
    ‖Series.val x - (Series.val z.value + Parts.residual N s w p z)‖ ≤ (M:ℝ)*stepSize a := by
  intro M x
  unfold x
  rw [finish,Parts.plusEq,add_sub_add_left_eq_sub]
  have h := (remainderValid N s a w p z).error
  rw [model,sideCap] at h
  exact h

theorem errorWith (N s a : ℕ) (w p : Bool) (v : Parts.Side × Parts.Side) :
    let M := budget orders Build.Q N s (Regular.mass N w) w p v
    let x := runWith orders Build.Q N s (Words.boxBits N) w p (model N a w) v
    ‖Series.val x - Parts.result N s w p v‖ ≤ (M:ℝ)*stepSize a := by
  intro M x
  unfold x M
  rw [runWith,Parts.minusEq,Parts.result,sub_sub_sub_comm,budget,Nat.cast_add,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (sideError N s a w p v.1) (sideError N s a w p v.2))

theorem runError (N s c : ℕ) (w p : Bool) (v : Parts.Side × Parts.Side) :
    let x := run orders Build.Q N s (Words.boxBits N) c (Regular.sampleBits N) w p (Regular.samples N w) v
    ‖Series.val x - Parts.result N s w p v‖ ≤ stepSize c/4 := by
  let M := budget orders Build.Q N s (Regular.mass N w) w p v
  exact (errorWith N s (c+extra M) w p v).trans (extraStep c M)

end Rectangles.Analysis.Digits.Fast.Fields
