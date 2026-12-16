import FastIndexCore
import FastReaderCore
import FastFarCore
import FastFieldCore
import FastLevelRead
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s m b k d D u j : ℕ} {w p : Bool}

open Series (Counted)

theorem prefixCost (N s : ℕ) (a : PreparedZ) (e : ℕ) :
    (readPrefix N s a e).reads ≤ 39 := by
  rw [readPrefix]
  split
  · exact Nat.zero_le _
  · dsimp only
    rw [leafEq]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (accessCost ..) (accessCost ..))
      (accessCost ..)) (le_refl 3)

theorem queryCost (N s : ℕ) (a : PreparedZ) (l r : ℕ) :
    (query N s a l r).reads ≤ 78 := by
  rw [query]
  split
  · exact Nat.add_le_add (prefixCost ..) (prefixCost ..)
  · exact Nat.zero_le _

noncomputable def lastValue (N s e : ℕ) (w p : Bool) (U : Leaf) :=
  let l := floorBlock (width N 2) e
  let u := Line.angle N s
  (match U.tips.getD (e-l) Tips.empty with
    | .empty => 0
    | .one i => Nodal.targetRow N u w p (l+i)
    | .many a b c => Nodal.arrayRow N u w p (extract (Nodal.angle N u) (l+a) (l+b) (l+c))) +
    farValue N u l (e-l) p U

noncomputable def sumParts (N s k e : ℕ) (w p : Bool) : Option Pieces → ℂ
  | none => 0
  | some z =>
    partValue N s (width N 4) k w p z.high + partValue N s (width N 3) k w p z.mid +
      partValue N s (width N 2) k w p z.low + lastValue N s e w p z.tail

end Rectangles.Analysis.Digits.Fast.Level
