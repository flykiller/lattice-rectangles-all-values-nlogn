import FastSingleSide
namespace Rectangles.Analysis.Digits.Fast.Single
open Line Line.Fixed Safe Far Level
open Interp (Answer)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b i c k : ℕ} {w p : Bool}


open Transfer

def indexBound (v : Interp.Output × Interp.Output) := max (top v.1) (top v.2)

-- When many intervals are served, build once at the largest indexBound and
-- use applyBoth. This specialization needs no assumed bound on the indices.
def run (N s c : ℕ) (w p : Bool) (v : Interp.Output × Interp.Output) :=
  let m := indexBound v
  applyBoth N s m c w p (build N m (needed N (bits m c))) v

theorem intervalSpec {R : ReadZ} (hn : 2^32 ≤ N) (hs : s < grid N)
    (hR : Line.precise N (reader b R)) (l r : ℕ) (hr : r ≤ N.sqrt) (w p : Bool) (c : ℕ) :
    let t := model N b R w p
    let T := standardRows N (denominator N) (c+1)
    let v := sampleInterval N s Build.Q Build.D p t T l r
    let y := Interp.run Nodal.orders id N s (Words.rowBits N) (c+1) p v.data
    let out := run N s c w p y
    let j := coeffBits N+2
    sideWork v.data.1 + sideWork v.data.2 ≤ 488 ∧
    v.reads ≤ sampleCap Build.Q Build.D ∧
    ‖result N s j l r w p out - Safe.sums (balanced N) (Far.targetRow N s w p) l r‖ ≤
      8*wideTol N s + 122*stepSize c := by
  intro t T v y out j
  obtain ⟨he,hv,hz⟩ := Interp.intervalSpec hn hs hR l r hr w p c
  refine ⟨he,hv,?_⟩
  have hx := errorWith (N:=N) (k:=indexBound y) (by omega) s j l r c w p y le_rfl
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hx hz).trans_eq ?_)
  ring

end Rectangles.Analysis.Digits.Fast.Single
