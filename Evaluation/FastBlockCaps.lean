import FastBlockCore
import FastPoleTables

namespace Rectangles.Analysis.Digits.Fast.Online
open Line
variable {n : ℕ}

def mag (z : VecZ) := z.1.natAbs+z.2.natAbs
theorem left {z : VecZ} (h : mag z ≤ n) : z.1.natAbs ≤ n := (Nat.le_add_right _ _).trans h
theorem right {z : VecZ} (h : mag z ≤ n) : z.2.natAbs ≤ n := (Nat.le_add_left _ _).trans h

theorem subVec (u v : VecZ) :
    mag (u.1-v.1,u.2-v.2) ≤ mag u + mag v := by
  unfold mag
  exact (Nat.add_le_add (Int.natAbs_sub_le ..) (Int.natAbs_sub_le ..)).trans_eq (by ring)
def blockCap (u : Box.Block) := square mag u.sums

end Rectangles.Analysis.Digits.Fast.Online
