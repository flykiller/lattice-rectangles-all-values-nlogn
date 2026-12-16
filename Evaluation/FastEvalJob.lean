import FastEvalCosted
import FastEvalAddress
namespace Rectangles.Analysis.Digits.Fast.NodeEval
open Line Line.Fixed Safe Far Level Transfer Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
variable {N s b l r i m a d n q c t k : ℕ} {w p : Bool}


attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
open Direct

def jobQ (n : ℕ) (h : Fin n → Fin orders) (N s m b c e : ℕ)
    (w p : Bool) (T : Rows) (u : Fin n → VecZ) : Level.Job → Fraction
  | .empty => ⟨0,0,1⟩
  | .one i => oneQ N s m c i w p
  | .row r => rowQ n h N s m b c e w p r (rowData n N s m c p r T) u

theorem jobError (hn : 2 ≤ N) (hm : 0 < m) (s c : ℕ) (w p : Bool)
    (j : Level.Job) (hj : proper j) :
    ‖Series.val (jobQ orders id N s m (Words.rowBits N) c (Regular.sampleBits N) w p
        (rows orders N) (Regular.samples N w) j) -
       ideal (Nodal.targetRow N ((s:ℝ)/m) w p) (Nodal.arrayRow N ((s:ℝ)/m) w p) j‖ ≤
       25*stepSize c := by
  have hc := small c
  cases j with
  | empty =>
    have hz : Series.val ⟨0,0,1⟩ = 0 := by simp [Series.val,Complex.ext_iff]
    rw [jobQ,ideal,hz,sub_self,norm_zero]
    positivity
  | one i => exact (oneError hn hm s c i w p).trans (by linarith)
  | row r =>
    rw [jobQ,ideal,dataEq]
    have he := rowAccuracy hn s hm r hj.1 hj.2 w p c
    rw [Int.cast_natCast] at he
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (rowQError N s c hm w p r _) he).trans (by linarith))

def blockQ (n q N s m c e b : ℕ) (w p : Bool) (C : ChartZ) (v : Array AxisData)
    (u : Fin n → VecZ) :=
  let M := qLimit n q N s m (Interp.mass n u) w p C v
  let a := c + extra M
  (boxQ n q N s m a b w p C v (Fields.build n N a e u)).out

theorem blockError (N s c : ℕ) (hm : 0 < m) (w p : Bool) (C : ChartZ) (v : Array AxisData) :
    let x := (s:ℝ)/m
    ‖Series.val (blockQ orders Build.Q N s m c (Regular.sampleBits N) (Words.boxBits N)
        w p C v (Regular.samples N w)) -
      jointSum (Words.boxBits N) v (weightZ N C p) w (growthR N)
        (diffZ N (Nodal.offZ N x C)) (diffZ N (Nodal.slZ N x C)) (Nodal.scaleZ N x C)‖ ≤
    stepSize c/4 := by
  let M := qLimit orders Build.Q N s m (Interp.mass orders (Regular.samples N w)) w p C v
  have he := (boxQValid N s (c+extra M) (Words.boxBits N) hm w p C v).error
  rw [Fields.model,boxQCap] at he
  exact he.trans (extraStep c M)

