import FastReaderCore
import FastFieldCore
import FastLevelScan
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s m b k d D u j : ℕ} {w p : Bool}

def choose (N u d : ℕ) (T : BankZ) : ChildZ :=
  if localSize N u ∣ localSize N d ∧ 40*localSize N u ≤ localSize N d then some (u,T)
  else none


def build (A : ℕ → Weights) (b k N : ℕ) (w p : Bool) (R : ReadZ) : Layers :=
  let l := width N 2
  let m := width N 3
  let h := width N 4
  let lo := stage A b k N l m w p R none
  let mi := stage A b k N m h w p R (choose N l m lo)
  let hi := stage A b k N h 0 w p R (choose N m h mi)
  ⟨hi,mi,lo⟩

noncomputable def unpackLayers (k : ℕ) (t : Layers) : Banks :=
  ⟨restore k t.high,restore k t.mid,restore k t.low⟩

theorem chooseEq (k N u d : ℕ) (T : BankZ) :
    view k (choose N u d T) = pickChild N u d (restore k T) := by
  classical
  have he : (localSize N u ∣ localSize N d ∧ 40*localSize N u ≤ localSize N d) ↔
      reuseAt N u d := Iff.rfl
  by_cases h : reuseAt N u d
  · rw [pickChild,ite_eq_left h,choose,ite_eq_left (he.mpr h)]
    rfl
  · rw [pickChild,ite_eq_right h,choose,ite_eq_right (mt he.mp h)]
    rfl

theorem buildEq (b N : ℕ) (w p : Bool) (R : ReadZ) :
    let k := coeffBits N+2
    unpackLayers k (build line b k N w p R) = nodeBanks (reader b R) N w p := by
  intro k
  have h (x y : ℕ) (C : ChildZ) :
      restore k (stage line b k N x y w p R C) =
      nodeTable N x y (localScale N x) w p (reader b R) (view k C) :=
    stageEq b N x y w p R C
  simp only [unpackLayers,build,h,chooseEq,nodeBanks,nodeAdvance]
  rfl

end Rectangles.Analysis.Digits.Fast.Level
