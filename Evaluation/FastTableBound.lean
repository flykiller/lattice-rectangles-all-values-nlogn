import FastBlockWidths
import FastCatalogBoxWidth
import RoundSigned

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Line.Fixed Line.Build
open Nodal (orders)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {N : ℕ}

-- All directions used by the executable layout have strictly positive first coordinate.
theorem computedBlock {z : Shape} (hz : z ∈ shapeCodes N) {k : Key}
    (hk : k ∈ keysZ N globalCap) {c : OrderCode} (hc : c ∈ orderCodes (2^z.1) (2^z.2)) :
    storedBlock (Words.boxSigned N)
      (Catalogue.block D Q (Words.boxBits N) N (Catalogue.weights D Q) z k c) := by
  have hp : 0 < c.1.1 :=
    (show (0 : ℤ) < 1 by decide).trans_le
      (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hc).1).1).1
  rw [Catalogue.blockEq _ _ _ _ hp]
  exact rawBlockStored hz hk c

theorem computedBank (N : ℕ) (dirs : ℕ → ℕ → Array VecZ) :
    Online.boxCap (Catalogue.bank orders Q (Catalogue.width orders Q N) N dirs) ≤
      2^Words.boxSigned N := by
  rw [Catalogue.widthEq, Catalogue.bank]
  apply writtenBank
  exact fun _ hz _ hk _ hc ↦ computedBlock hz hk hc

end Rectangles.Analysis.Digits.Fast.RegularCount
