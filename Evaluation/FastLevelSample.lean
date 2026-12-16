import FastReaderCore
import FastLevelServe
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
open Series (Counted)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s b k d j : ℕ} {w p : Bool}

def sampleCap (q d : ℕ) := readCap q d + 8*rowCap d

theorem sampleCost {a : PreparedZ} (h : ready a.layers) (N s q d : ℕ) (p : Bool)
    (T : RowTables) (l r : ℕ) :
    (sampleInterval N s q d p a T l r).reads ≤ sampleCap q d := by
  let v := readInterval N s q d a l r
  have hh := Nat.add_le_add (Nat.add_le_add (readIntervalCost h N s q d l r)
    (serveCost N s d r p T v.data.1)) (serveCost N s d (l-1) p T v.data.2)
  exact hh.trans (le_of_eq (by unfold sampleCap; ring))

theorem endDifference {x y u v z : ℂ} {a b : ℝ} (hx : ‖x-u‖ ≤ 4*(24*a))
    (hy : ‖y-v‖ ≤ 4*(24*a)) (hz : ‖(u-v)-z‖ ≤ 8*b) :
    ‖(x-y)-z‖ ≤ 8*b+192*a := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (u-v) _).trans ?_
  rw [sub_sub_sub_comm x y u v]
  exact (add_le_add ((norm_sub_le _ _).trans (add_le_add hx hy)) hz).trans (le_of_eq (by ring))

theorem sampleSpec {R : ReadZ} (hn : 2^32 ≤ N) (hs : s < grid N)
    (hR : Line.precise N (reader b R)) (l r : ℕ) (hr : r ≤ N.sqrt) (w p : Bool) (c : ℕ) :
    let a := model N b R w p
    let v := sampleInterval N s Build.Q Build.D p a (standardRows N (denominator N) c) l r
    let k := coeffBits N+2
    v.reads ≤ sampleCap Build.Q Build.D ∧
    ‖(servedValue N s k r c w p v.data.1 - servedValue N s k (l-1) c w p v.data.2) -
      Safe.sums (balanced N) (Far.targetRow N s w p) l r‖ ≤ 8*wideTol N s + 192*stepSize c := by
  intro a v k
  constructor
  · exact sampleCost (a:=a) (Level.depth line b k N w p R) N s Build.Q Build.D p
      (standardRows N (denominator N) c) l r
  · have h := intervalProper hn hs l r hr b w p R
    let u := readInterval N s Build.Q Build.D a l r
    have hx := serveError hn s k r c w p u.data.1 h.1
    have hy := serveError hn s k (l-1) c w p u.data.2 h.2
    exact endDifference (a:=stepSize c) hx hy (readIntervalSpec hn hs hR l r hr w p).2

end Rectangles.Analysis.Digits.Fast.Level
