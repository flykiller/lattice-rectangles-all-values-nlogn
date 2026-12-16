import FastEvalReader
open Lean Rectangles.Analysis Rectangles.Analysis.Digits.Fast
set_option maxHeartbeats 24000000
set_option maxRecDepth 8192
run_cmd do
  Elab.Command.liftCoreM do
    Rectangles.RegReplay.extend ``NodeEval.modelReader
      [(``Line.Nodal.regularValues,``RegData.values),
       (``Line.Nodal.regularError,``RegData.regularError),
       (``Regular.samples,``RegData.vector),
       (``Regular.samplesEq,``RegData.samplesEq)]

namespace Rectangles.Analysis.Digits.Fast.NodeEval
open Line Line.Fixed Safe Far Level Transfer Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
variable {N s b l r i m a d n q c t k : ℕ} {w p : Bool}


attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Direct.sources
  LeafBank.material Box.model RegData.vector

def nodes (N : ℕ) : ReadZ :=
  Direct.gatherNodes (Direct.sources N) N (initEval N (RegData.vector N))

theorem nodesValid (hn : 2^32 ≤ N) :
    Direct.onValid N (reader (Direct.bits N) (nodes N)) :=
  Resampled.Rectangles.Analysis.Digits.Fast.NodeEval.modelReader hn

def prepare (N : ℕ) : Direct.Four := Direct.setup N (Direct.bits N) (nodes N)

theorem answers (hn : 2^32 ≤ N) :
    let z := NodeEval.prepare N
    ∀ s l r : ℕ, s < grid N → 1 ≤ l → r ≤ N.sqrt → ∀ w p : Bool,
      let a := Direct.query z s l r w p
      0 < a.den ∧ (l > r → Series.val a = 0) ∧
      ‖Series.val a - Rectangles.Paper.T06.sum N s l r w p‖^8 *
        (N:ℝ)^(if w then 19 else 23 : ℕ) ≤ 1 :=
  Direct.direct hn (nodesValid hn)

