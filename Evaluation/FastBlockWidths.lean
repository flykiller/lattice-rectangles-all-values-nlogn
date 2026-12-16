import FastTableInputs
import FastRawBlock
import RoundSigned

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Line.Fixed Line.Build
open Nodal (orders)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {N : ℕ}

theorem rawBlockStored {z : Shape} (hz : z ∈ shapeCodes N) {k : Key}
    (hk : k ∈ keysZ N globalCap) (c : OrderCode) :
    storedBlock (Words.boxSigned N) (Box.rawBlock N z k c) := by
  unfold storedBlock Box.rawBlock
  dsimp only
  intro i hi v hv
  rw [Array.size_ofFn] at hi
  rw [tabGet _ _ hi, List.mem_toArray, (sortSpec _ _).1] at hv
  exact Words.boxFits hz hk c ⟨i,hi⟩ v hv

theorem signedBoxLinear (N : ℕ) :
    Words.boxSigned N ≤ (Words.boxSlope + Words.boxIntercept) * precision N := by
  have h := (Words.widths N).2
  have hi := Nat.le_mul_of_pos_right Words.boxIntercept (precisionPos N)
  rw [Nat.add_mul]
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 10)).trans
    (h.trans (Nat.add_le_add_left hi _))

end Rectangles.Analysis.Digits.Fast.RegularCount
