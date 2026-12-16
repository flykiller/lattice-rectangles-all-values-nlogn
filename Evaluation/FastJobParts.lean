import FastJobRange
import FastChartSlots

namespace Rectangles.Analysis.Digits.Fast
namespace Level
open Transfer
def partJob (N s d : ℕ) : Option SmallPart → Job
  | none => .empty
  | some z => dispatch N s (localSize N d) z.near

end Level
namespace Online
open Line Line.Fixed Level Transfer Finset

def orderedJobs (N s e : ℕ) : Option Bundle → Prop
  | none => True
  | some z =>
    inRange N (partJob N s (width N 4) z.high) ∧
    inRange N (partJob N s (width N 3) z.mid) ∧
    inRange N (partJob N s (width N 2) z.low) ∧
    inRange N (leafJob N s e z.tail)

end Online
end Rectangles.Analysis.Digits.Fast
