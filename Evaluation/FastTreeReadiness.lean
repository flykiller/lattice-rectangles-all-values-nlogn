import FastLeafCacheWidth
import FastLayerFit
import FastTableBound
import FastLeafOrdered
import FastDirectionBatch
import FastDirectionCost
import FastCatalogMatrix

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Line.Fixed Level Transfer
open Nodal (orders)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  Catalogue.makeLine Transfer.line LeafBank.material

variable {N s L M e b : ℕ} {R : ReadZ}

theorem directionBank (N : ℕ) :
    Online.boxCap (Direction.store N Direction.table) ≤ 2^Words.boxSigned N := by
  have hb := computedBank N Direction.table
  rw [Catalogue.widthEq] at hb
  exact hb

theorem treeBuilt (hn : 2^32 ≤ N) (hm : 151*precision N ≤ M) (s : ℕ) (w p : Bool)
    (hv : layersFit L (Level.build Transfer.line b (coeffBits N+2) N w p R)) :
    ReaderData L (Words.boxSigned N) (signedBits N) M orders N s
      (LeafPath.computedTree N b R w p) :=
  readerBuilt hn hm (directionBank N) hv (fun _ he ↦ leafBuilt hn he s w)

-- The two direction orders may differ on ties. Compare the selected packets,
-- without assuming equality of the direction arrays themselves.
theorem selectedPacket (N s e b : ℕ) (R : ReadZ) (w p : Bool) :
    packedEnd orders Build.Q N s e
      (readPrefix N s (LeafPath.computedTree N b R w p) e).data =
      Level.side N s e (readPrefix N s (LeafPath.target N b R w p) e).data := by
  change Direction.compress N s Build.Q orders e (readPrefix N s
    (make N (Direction.store N Direction.table)
      (Level.build Transfer.line b (coeffBits N+2) N w p R) (LeafBank.material N w)) e).data = _
  rw [Direction.prefixEq, show Direction.store N Box.angles = Box.model N from Catalogue.bankEq N]
  rfl

theorem jobsBuilt (hn : 2^32 ≤ N) (hx : s < grid N) (he : e ≤ N.sqrt)
    (b : ℕ) (R : ReadZ) (w p : Bool) :
    let z := packedEnd orders Build.Q N s e
      (readPrefix N s (LeafPath.computedTree N b R w p) e).data
    Online.orderedJobs N s e z ∧ orderly N s e z := by
  rw [selectedPacket]
  exact ⟨LeafPath.sideRange hn hx he b w p R, LeafPath.sideProper hn hx he b w p R⟩

theorem prefixBuilt (hn : 2^32 ≤ N) (hm : 151*precision N ≤ M) (hx : s < grid N)
    (w p : Bool) (hv : layersFit L (Level.build Transfer.line b (coeffBits N+2) N w p R)) :
    ∀ e ≤ N.sqrt, prefixOK L (Words.boxSigned N) (signedBits N) M orders Build.Q N s e
      (readPrefix N s (LeafPath.computedTree N b R w p) e).data :=
  (treeBuilt hn hm s w p hv).ready (fun _ he ↦ (jobsBuilt hn hx he b R w p).1)
    (fun _ he ↦ (jobsBuilt hn hx he b R w p).2)

end Rectangles.Analysis.Digits.Fast.RegularCount
