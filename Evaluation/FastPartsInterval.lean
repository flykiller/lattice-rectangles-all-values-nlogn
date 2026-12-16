import FastFieldCore
import FastPartsSide
namespace Rectangles.Analysis.Digits.Fast.Parts
open Line Line.Fixed Safe Far Level Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k : ℕ} {w p : Bool}

open Transfer

def budget (n N s m : ℕ) (p : Bool) (v : Single.Output × Single.Output) :=
  max (sideLimit n N s m p v.1) (sideLimit n N s m p v.2)


def run (n N s k l r b c h : ℕ) (w p : Bool) (samples : Fin n → VecZ)
    (v : Single.Output × Single.Output) :=
  let a := c + extra (budget n N s (Interp.mass n samples) p v)
  runWith n N s k l r b w p (Regular.build n N a h samples) v

noncomputable def result (N s : ℕ) (w p : Bool) (u : Side × Side) :=
  (Series.val u.1.value + residual N s w p u.1) - (Series.val u.2.value + residual N s w p u.2)

theorem errorWith (N s k l r a : ℕ) (w p : Bool) (v : Single.Output × Single.Output) :
    let M := budget orders N s (Regular.mass N w) p v
    let u := runWith orders N s k l r (keepBits N) w p (Regular.model N a w) v
    ‖result N s w p u - Single.result N s k l r w p v‖ ≤ 8*((M:ℝ)*stepSize a) := by
  intro M u
  rw [result,Single.result,sub_sub_sub_comm]
  have hx := sideError (M:=M) N s k r a w p v.1 (le_max_left _ _)
  have hy := sideError (M:=M) N s k (l-1) a w p v.2 (le_max_right _ _)
  exact ((norm_sub_le _ _).trans (add_le_add hx hy)).trans_eq (by ring)

theorem runError (N s k l r c : ℕ) (w p : Bool) (v : Single.Output × Single.Output) :
    let u := run orders N s k l r (keepBits N) c (Regular.sampleBits N) w p (Regular.samples N w) v
    ‖result N s w p u - Single.result N s k l r w p v‖ ≤ 2*stepSize c := by
  let M := budget orders N s (Regular.mass N w) p v
  refine (errorWith N s k l r (c+extra M) w p v).trans ?_
  exact (mul_le_mul_of_nonneg_left (extraStep c M) (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring)

theorem intervalSpec {R : ReadZ} (hn : 2^32 ≤ N) (hs : s < grid N)
    (hR : Line.precise N (reader b R)) (l r : ℕ) (hr : r ≤ N.sqrt) (w p : Bool) (c : ℕ) :
    let t := model N b R w p
    let T := standardRows N (denominator N) (c+1)
    let v := sampleInterval N s Build.Q Build.D p t T l r
    let y := Interp.run Nodal.orders id N s (Words.rowBits N) (c+1) p v.data
    let out := Single.run N s c w p y
    let j := coeffBits N+2
    let u := run orders N s j l r (keepBits N) c (Regular.sampleBits N) w p (Regular.samples N w) out
    sideWork v.data.1 + sideWork v.data.2 ≤ 488 ∧
    v.reads ≤ sampleCap Build.Q Build.D ∧
    ‖result N s w p u - Safe.sums (balanced N) (Far.targetRow N s w p) l r‖ ≤
      8*wideTol N s + 124*stepSize c := by
  intro t T v y out j u
  obtain ⟨he,hv,hz⟩ := Single.intervalSpec hn hs hR l r hr w p c
  refine ⟨he,hv,?_⟩
  have hx := runError N s j l r c w p out
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hx hz).trans_eq ?_)
  ring

end Rectangles.Analysis.Digits.Fast.Parts
