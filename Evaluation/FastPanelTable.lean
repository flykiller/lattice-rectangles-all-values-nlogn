import FastPanelTerms

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 130000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

open Line.ZTransform
variable {a : Digits.Code} {B : ℕ}

def weightBits (N d B : ℕ) :=
  B + extra N.sqrt + extra (magnitude N d + 1*1 + 1) + extra (1+1+1)

/-- The only table of window weights used by both columns and every centre. -/
def weightsAt (N d B : ℕ) := WindowDigits.clipped N (weightBits N d B)
def fromTable (T : Array ℤ) (i : ℕ) : Digits.Code := ⟨1,fun _ ↦ (T.getD i 0,0)⟩

def compute (N d B : ℕ) (T : Array ℤ) (b : Bool) (a : Digits.Code) (j : ℕ) :=
  (sumCode N d b j a (fromTable T)).eval B

theorem sameTerm (N d B : ℕ) (b : Bool) (j i : ℕ) (a : Digits.Code) :
    (term N d b j a (fromTable (weightsAt N d B)) i).eval (B+extra N.sqrt) =
      (term N d b j a (win N) i).eval (B+extra N.sqrt) := by
  simp only [term,Digits.mul,limit,fromTable,win,weightsAt,weightBits,Ladder.raise]

theorem shared (N d B : ℕ) (b : Bool) (j : ℕ) (a : Digits.Code) :
    compute N d B (weightsAt N d B) b a j = (sumCode N d b j a (win N)).eval B := by
  simp only [compute,sumCode,Digits.combine,List.length_range,sameTerm]

theorem precise (hn : 2 ≤ N) (hj : j < d) (b : Bool)
    (ha : Good a c) (hc : ‖c‖ ≤ 1) (B : ℕ) :
    ‖unpack B (compute N d B (weightsAt N d B) b a j) - coeff N b c j‖ ≤ stepSize B := by
  rw [shared]
  exact (sumGood hn hj b ha hc).accurate B

theorem heightBound (N d j : ℕ) (b : Bool) (a : Digits.Code) :
    (sumCode N d b j a (win N)).bound = N.sqrt * magnitude N d := by
  simp [sumCode,Digits.combine,term,Digits.mul,limit,win,Ladder.raise]

end Rectangles.Analysis.Digits.Fast.Panel
