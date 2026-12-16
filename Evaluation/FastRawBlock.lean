import FastBlockCore
import RoundSlot

namespace Rectangles.Analysis.Digits.Fast.Box
open Line Line.Fixed Safe Far Build

noncomputable def rawBlock (N : ℕ) (z : Shape) (k : Key) (c : OrderCode) : Block :=
  let F := Build.frame N z k
  let G := fields Q D (growthR N) F
  let p := (sortRun (gridBox (2^z.1) (2^z.2)) (surrogate (2^z.2) c)).out
  let q := (splitRow (Nodal.mark F) p 0).out
  let accum := fun i => Words.scanZ (encode (Words.boxBits N) ∘ G i) p 0
  ⟨p.toArray,q.1.toArray,q.2.toArray,Array.ofFn fun i => (accum i).toArray⟩

end Rectangles.Analysis.Digits.Fast.Box
