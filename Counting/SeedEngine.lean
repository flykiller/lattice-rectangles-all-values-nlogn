import FastSeedInteger
import SeedInit
import RoundBasic
namespace Rectangles.Analysis.Seeds
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

-- D and the two arctangent sums are shared by all requests at a fixed H.




def seeds (N H : ℕ) :=
  let p := common H
  (digit H p true (-2) (grid N),digit H p false (radialFactor N) (9*grid N))

noncomputable section
variable {d H N : ℕ} {c : ℤ} {axis : Bool}

def value (H : ℕ) (axis : Bool) (c : ℤ) (d i : ℕ) :=
  let k := steps H
  let a := start H (common H) axis c d
  unpack (2*k) (iterate (2^(2*k)) a i)

theorem oneSquare (H : ℕ) (axis : Bool) (c : ℤ) (d i : ℕ) :
    ‖value H axis c d (i+1) - value H axis c d i * value H axis c d i‖ ≤
      stepSize (2*steps H) := by
  have he (D : ℤ) (a : VecZ) : iterate D a (i+1) =
      shrink D (times (iterate D a i) (iterate D a i)) := by simp only [iterate,Nat.fold_succ]
  simp only [value,he]
  rw [shrinkEq (2*steps H) (2*steps H),timesEq]
  exact encodeBound _ _

theorem seedCorrect (H : ℕ) (hd : 0 < d) (hc : |c| ≤ 6*(d:ℤ))
    (hr : 0 ≤ (argument axis c d).re) :
    ‖unpack H (digit H (common H) axis c d) - Complex.exp (argument axis c d)‖ ≤ stepSize H := by
  have h := exponential (H:=H) (value H axis c d) (angleBound axis hd hc) hr
    (initialError (steps H) axis hd hc) (oneSquare _ _ _ _)
  let k := steps H
  let a := start H (common H) axis c d
  have hs : H+(2*k-H) = 2*k := by unfold k steps; omega
  have e : digit H (common H) axis c d =
      encode H (value H axis c d k) := by
    change shrink (2^(2*k-H)) (iterate (2^(2*k)) a k) = encode H (unpack (2*k) _)
    rw [shrinkEq H (2*k-H),hs]
  rw [e]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (value H axis c d k) _).trans
    ((add_le_add (quantTight H _) h).trans_eq (by ring))

theorem radialPositive (N : ℕ) :
    0 ≤ (argument false (radialFactor N) (9*grid N)).re := by
  simp only [argument,Bool.false_eq_true,ite_false]
  positivity

theorem smallRotation (N : ℕ) : |(-2:ℤ)| ≤ 6*(grid N:ℤ) := by have := Safe.gridAll N; norm_num; omega

theorem seedsCorrect (hn : 2 ≤ N) (H : ℕ) :
    ‖unpack H (seeds N H).1 - (root (grid N))⁻¹‖ ≤ stepSize H ∧
    ‖unpack H (seeds N H).2 - (Safe.boosted N:ℂ)⁻¹‖ ≤ stepSize H := by
  have hm := (Safe.gridAll N).1
  rw [← rotationEq,← radialEq]
  exact ⟨seedCorrect H hm (smallRotation N) (by simp [argument]),
    seedCorrect H (by positivity) (radialSmall hn) (radialPositive N)⟩

end
end Rectangles.Analysis.Seeds
