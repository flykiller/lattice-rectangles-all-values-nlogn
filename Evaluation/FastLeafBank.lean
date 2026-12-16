import FastLeafConstruct
import FastOnlineSpec
namespace Rectangles.Analysis.Digits.Fast.LeafBank
open Line Line.Fixed Safe Far
open CyclicRow (Exact natural cosine sine cosineEq sineEq)
open Nodal (orders)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}

variable {f : Source}

theorem querySpec {R : Transfer.ReadZ} (hn : 2^32 ≤ N)
    (hR : Line.precise N (Transfer.reader b R)) (hf : agrees N w f) (p : Bool) :
    let S := Online.prepare N b R w p (build N f) (Regular.samples N w)
    ∀ s l r : ℕ, s < grid N → r ≤ N.sqrt →
      ‖Series.val (Online.query S s l r) - Safe.sums (balanced N) (Far.targetRow N s w p) l r‖ ≤
        8*wideTol N s + stepSize (coeffBits N) := by
  rw [buildEq hf]
  exact Online.querySpec hn hR w p

end Rectangles.Analysis.Digits.Fast.LeafBank
