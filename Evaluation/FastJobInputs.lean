import FastSingleInputs
import FastJobParts

namespace Rectangles.Analysis.Digits.Fast
namespace RegularCount
open Line Line.Fixed Level Transfer Online Finset
variable {N s m e : ℕ}

def nearTips : NearPacket → Tips
  | .flat t => t
  | .box _ _ t => t

theorem dispatchRange {S : Finset ℕ} (hs : s < grid N) (hm : m ≤ 2*N.sqrt)
    {p : NearPacket} (hc : captures S 0 (nearTips p)) (hp : ∀ i ∈ S, i ≤ N.sqrt) :
    inRange N (dispatch N s m p) := by
  cases p with
  | flat => exact zeroRange hc hp (cellCap hs hm).1 (cellCap hs hm).2
  | box => exact zeroRange hc hp (gridCap hs).1 (gridCap hs).2

theorem sliceRange {S : Finset ℕ} (hs : s < grid N) {v : Slice}
    (hc : captures S (floorBlock (width N 2) e) v.tips) (hp : ∀ i ∈ S, i ≤ N.sqrt) :
    inRange N (leafJob N s e v) :=
  captureRange hc hp (gridCap hs).1 (gridCap hs).2

def partCaptured (N d : ℕ) : Option SmallPart → Prop
  | none => True
  | some z => localSize N d ≤ 2*N.sqrt ∧
      ∃ S : Finset ℕ, captures S 0 (nearTips z.near) ∧ ∀ i ∈ S, i ≤ N.sqrt

theorem partRange {d : ℕ} (hs : s < grid N) {z : Option SmallPart}
    (hz : partCaptured N d z) : inRange N (partJob N s d z) := by
  cases z with
  | none => trivial
  | some z =>
    rw [partCaptured] at hz
    obtain ⟨hm,S,hc,hp⟩ := hz
    exact dispatchRange hs hm (p:=z.near) hc hp

theorem capturedJobs (hs : s < grid N) {z : Bundle}
    (ha : partCaptured N (width N 4) z.high)
    (hb : partCaptured N (width N 3) z.mid)
    (hc : partCaptured N (width N 2) z.low)
    {S : Finset ℕ} (ht : captures S (floorBlock (width N 2) e) z.tail.tips)
    (hp : ∀ i ∈ S, i ≤ N.sqrt) : orderedJobs N s e (some z) :=
  ⟨partRange hs ha, partRange hs hb, partRange hs hc, sliceRange hs ht hp⟩

end RegularCount
end Rectangles.Analysis.Digits.Fast
