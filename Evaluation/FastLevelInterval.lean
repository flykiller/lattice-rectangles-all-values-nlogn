import FastReaderCore
import FastBlockCore
import FastFieldCore
import FastLevelPacket
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
open Series (Counted)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s b k d j : ℕ} {w p : Bool}


theorem emitCost (q d : ℕ) (z : Option Reduced) :
    (emitPart q d z).reads ≤ nearCap q d := by
  cases z with
  | none => exact Nat.zero_le _
  | some v => exact nearCost q d v.near

noncomputable def smallValue (N s d k : ℕ) (w p : Bool) : Option SmallPart → ℂ
  | none => 0
  | some z => unpack k z.value / (Short.modulus N:ℂ)^94 +
      packetValue N s (localScale N d) (Line.angle N s) w p z.near

theorem emitEq (N s d k : ℕ) (w p : Bool) (z : Option Reduced) :
    smallValue N s d k w p (emitPart Build.Q Build.D z).data = piece N s d k w p z := by
  cases z with
  | none => rfl
  | some v => simp only [smallValue,emitPart,piece,packetValueEq]


theorem bundleCost (q d : ℕ) (z : Option Endpoint) : (emit q d z).reads ≤ 3*nearCap q d := by
  cases z with
  | none => exact Nat.zero_le _
  | some v =>
    exact (Nat.add_le_add (Nat.add_le_add (emitCost q d v.high) (emitCost q d v.mid))
      (emitCost q d v.low)).trans (le_of_eq (by ring))

noncomputable def bundleValue (N s k e : ℕ) (w p : Bool) : Option Bundle → ℂ
  | none => 0
  | some z =>
    smallValue N s (width N 4) k w p z.high + smallValue N s (width N 3) k w p z.mid +
      smallValue N s (width N 2) k w p z.low + leafResult N s e w p z.tail

theorem emitValue (N s k e : ℕ) (w p : Bool) (z : Option Endpoint) :
    bundleValue N s k e w p (emit Build.Q Build.D z).data = endpointValue N s k e w p z := by
  cases z with
  | none => rfl
  | some v => simp only [bundleValue,emit,endpointValue,emitEq]

def readCap (q d : ℕ) := 1208+4*d*(d+1)+6*nearCap q d

theorem readIntervalCost {a : PreparedZ} (h : ready a.layers) (N s q d l r : ℕ) :
    (readInterval N s q d a l r).reads ≤ readCap q d := by
  let v := withLeaves N s d a l r
  have hh := Nat.add_le_add (Nat.add_le_add (leavesCost h N s d l r)
    (bundleCost q d v.data.1)) (bundleCost q d v.data.2)
  exact hh.trans (le_of_eq (by unfold readCap; ring))

theorem readIntervalSpec {R : ReadZ} (hn : 2^32 ≤ N) (hs : s < grid N)
    (hR : Line.precise N (reader b R)) (l r : ℕ) (hr : r ≤ N.sqrt) (w p : Bool) :
    let a := model N b R w p
    let v := readInterval N s Build.Q Build.D a l r
    let k := coeffBits N+2
    v.reads ≤ readCap Build.Q Build.D ∧
    ‖(bundleValue N s k r w p v.data.1 - bundleValue N s k (l-1) w p v.data.2) -
      Safe.sums (balanced N) (Far.targetRow N s w p) l r‖ ≤ 8*wideTol N s := by
  intro a v k
  constructor
  · exact readIntervalCost (a:=a) (Level.depth line b k N w p R) N s Build.Q Build.D l r
  · simp only [v,readInterval,emitValue]
    exact (leavesSpec hn hs hR l r hr w p).2

end Rectangles.Analysis.Digits.Fast.Level
