import FastBlockCore
import FastFieldCore
import FastLevelSums
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
open Series (Counted)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s b k d j : ℕ} {w p : Bool}


def nearCap (q d : ℕ) := 3*axisCap q d + 5

theorem nearCost (q d : ℕ) (v : Data) :
    (packNear q d v).reads ≤ nearCap q d := by
  cases v with
  | flat => exact Nat.zero_le _
  | box c z =>
    exact Nat.add_le_add (tabulateBound (takeAxis q d z.1 z.2) 3 (axisCap q d)
      (fun a _ => axisCost q d z.1 z.2 a)) (cornersEq c z.1 z.2).2

noncomputable def packetValue (N s m : ℕ) (u : ℝ) (w p : Bool) : NearPacket → ℂ
  | .flat v => Nodal.readTips (Nodal.targetRow N u w p) (Nodal.arrayRow N u w p)
      (middle N s m) v
  | .box c a t =>
    jointSum (Words.boxBits N) a (weightZ N c p) w (growthR N)
      (diffZ N (Nodal.offZ N u c)) (diffZ N (Nodal.slZ N u c)) (Nodal.scaleZ N u c) +
    Nodal.readTips (Nodal.targetRow N u w p) (Nodal.arrayRow N u w p) (Nodal.angle N u) t

theorem packetValueEq (N s m : ℕ) (u : ℝ) (w p : Bool) (v : Data) :
    packetValue N s m u w p (packNear Build.Q Build.D v).data =
      Level.evaluate N s m u w p v := by
  cases v with
  | flat => rfl
  | box c z =>
    rcases z with ⟨h,t⟩
    simp only [packNear,packetValue,jointSumEq,(cornersEq c h t).1,
      Level.evaluate,Box.value,Box.decode]

end Rectangles.Analysis.Digits.Fast.Level
