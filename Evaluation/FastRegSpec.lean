import FastRegReplay
import FastRegSamples

open Lean Rectangles.Analysis Rectangles.Analysis.Digits.Fast
set_option maxHeartbeats 24000000
set_option maxRecDepth 8192
run_cmd do
  Elab.Command.liftCoreM do
    Rectangles.RegReplay.specialize ``LeafPath.querySpec
      [(``Line.Nodal.regularValues,``RegData.values),
       (``Line.Nodal.regularError,``RegData.regularError),
       (``Regular.samples,``RegData.vector),
       (``Regular.samplesEq,``RegData.samplesEq)]

namespace Rectangles.Analysis.Digits.Fast.RegData
open Line Line.Fixed Safe Far Level Transfer
variable {N b : ℕ}

def prepare (N b : ℕ) (R : ReadZ) (w p : Bool) :=
  LeafPath.prepare N b R w p (vector N w)

theorem querySpec {R : ReadZ} (hn : 2^32 ≤ N) (hR : Line.precise N (reader b R))
    (w p : Bool) :
    let S := RegData.prepare N b R w p
    ∀ s l r : ℕ, s < grid N → r ≤ N.sqrt →
      ‖Series.val (Online.query S s l r) - Safe.sums (balanced N) (Far.targetRow N s w p) l r‖ ≤
        8*wideTol N s + stepSize (coeffBits N) :=
  Resampled.Rectangles.Analysis.Digits.Fast.LeafPath.querySpec hn hR w p

