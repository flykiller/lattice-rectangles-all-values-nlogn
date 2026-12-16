import FastPoleConvert
import FastInterpSide
namespace Rectangles.Analysis.Digits.Fast.Interp
open Line Line.Fixed Safe Far Finset
open Series (asC Fraction)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s n k d b : ℕ}

open Nodal (orders)
open Level
variable {a c : ℕ} {w p : Bool}


open Transfer

def limit (n : ℕ) (h : Fin n → Fin orders) (N : ℕ) (p : Bool) (v : Input × Input) :=
  max (sideLimit n h N p v.1) (sideLimit n h N p v.2)

def run (n : ℕ) (h : Fin n → Fin orders) (N s b c : ℕ) (p : Bool) (v : Input × Input) :=
  let a := c + extra (limit n h N p v)
  runWith n h N s a b c p (prepare n N a) v

noncomputable def result (N s k l r : ℕ) (w p : Bool) (v : Output × Output) :=
  decode N s k r w p v.1 - decode N s k (l-1) w p v.2

theorem errorWith (N s k l r a c : ℕ) (w p : Bool) (v : Input × Input) :
    let M := limit orders id N p v
    let out := runWith orders id N s a (Words.rowBits N) c p (prepare orders N a) v
    ‖result N s k l r w p out -
      (servedValue N s k r c w p v.1 - servedValue N s k (l-1) c w p v.2)‖ ≤
      192*((M:ℝ)*stepSize a) := by
  intro M out
  have hx := sideError (M:=M) N s k r a c w p v.1 (le_max_left _ _)
  have hy := sideError (M:=M) N s k (l-1) a c w p v.2 (le_max_right _ _)
  rw [result,sub_sub_sub_comm]
  exact ((norm_sub_le _ _).trans (add_le_add hx hy)).trans_eq (by ring)

theorem runError (N s k l r c : ℕ) (w p : Bool) (v : Input × Input) :
    let out := run orders id N s (Words.rowBits N) c p v
    ‖result N s k l r w p out -
      (servedValue N s k r c w p v.1 - servedValue N s k (l-1) c w p v.2)‖ ≤
      48*stepSize c := by
  let M := limit orders id N p v
  refine (errorWith N s k l r (c+extra M) c w p v).trans ?_
  exact (mul_le_mul_of_nonneg_left (extraStep c M) (by norm_num : (0:ℝ) ≤ 192)).trans_eq (by ring)

-- One guard bit on the central terms absorbs all new interpolation errors.
-- The read counter is for sampleInterval only, before run processes its result.
theorem intervalSpec {R : ReadZ} (hn : 2^32 ≤ N) (hs : s < grid N)
    (hR : Line.precise N (reader b R)) (l r : ℕ) (hr : r ≤ N.sqrt) (w p : Bool) (c : ℕ) :
    let t := model N b R w p
    let T := standardRows N (denominator N) (c+1)
    let v := sampleInterval N s Build.Q Build.D p t T l r
    let out := run orders id N s (Words.rowBits N) (c+1) p v.data
    let k := coeffBits N+2
    sideWork v.data.1 + sideWork v.data.2 ≤ 488 ∧
    v.reads ≤ sampleCap Build.Q Build.D ∧
    ‖result N s k l r w p out - Safe.sums (balanced N) (Far.targetRow N s w p) l r‖ ≤
      8*wideTol N s + 120*stepSize c := by
  intro t T v out k
  obtain ⟨_,he,hv,hz⟩ := Level.preparedSpec hn hs hR l r hr w p (c+1)
  refine ⟨he,hv,?_⟩
  have hx := runError N s k l r (c+1) w p v.data
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hx hz).trans_eq ?_)
  rw [show stepSize (c+1) = stepSize c/2 by unfold stepSize; rw [pow_succ]; ring]
  ring

end Rectangles.Analysis.Digits.Fast.Interp
