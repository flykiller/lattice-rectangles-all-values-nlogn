import DigitBasePoint

namespace Rectangles.Analysis.Digits.Cached
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

-- Round a shared value to a coarser scale. Keep the exact evaluator
-- available for requests with less than two guard bits.
def stored (a : Code) (H : ℕ) (v : VecZ) : Code :=
  ⟨a.bound,fun B => if B+2 ≤ H then ZTransform.shrink (2^(H-B)) v else a.eval B⟩
def save (H : ℕ) (a : Code) := stored a H (a.eval H)

-- Evaluate the half power only once when squaring.
def square (a : Code) : Code :=
  ⟨1,fun B =>
    let g := extra (a.bound+a.bound+1)
    let H := B+g
    let v := a.eval H
    ZTransform.shrink (2^(g+H)) (times v v)⟩

def binary (a : Code) (n : ℕ) : Code :=
  if n = 0 then num 1 else
    let b := square (binary a (n/2))
    if n%2 = 0 then b else limit (mul b a) 1
termination_by n
decreasing_by omega

def levels (n : ℕ) : ℕ := if n = 0 then 0 else levels (n/2) + 1
termination_by n
decreasing_by omega

noncomputable section
variable {a : Code} {x : ℂ}

theorem storedGood (ha : Good a x) (H : ℕ) (v : VecZ)
    (hv : ‖unpack H v - x‖ ≤ stepSize H) : Good (stored a H v) x := by
  refine ⟨ha.bounded,fun B => ?_⟩
  simp only [stored]
  split
  · rename_i h
    rw [shrinkEq B,Nat.add_sub_of_le (by omega)]
    apply rounded
    have hh := precisionStep B (H-B) 1 (by
      have ht : 2^2 ≤ (2:ℕ)^(H-B) := Nat.pow_le_pow_right (by decide) (by omega)
      exact ht)
    rw [Nat.add_sub_of_le (by omega),Nat.cast_one,one_mul] at hh
    exact hv.trans hh
  · exact ha.accurate _

theorem saveGood (ha : Good a x) (H : ℕ) : Good (save H a) x :=
  storedGood ha H _ (ha.accurate _)

theorem squareGood (ha : Good a x) (hx : ‖x‖ ≤ 1) : Good (square a) (x*x) := by
  refine ⟨?_,(ha.product ha).accurate⟩
  simp only [square,Nat.cast_one,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hx

theorem binaryGood (ha : Good a x) (hx : ‖x‖ ≤ 1) (n : ℕ) :
    Good (binary a n) (x^n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [binary]
    split
    · rename_i h; simpa [h] using goodNum 1
    · have hp : ‖x^(n/2)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
      have h := squareGood (ih (n/2) (by omega)) hp
      dsimp only
      split
      · rwa [← pow_add,show n/2+n/2 = n by omega] at h
      · have ht := h.product ha
        rw [← pow_add,← pow_succ,show n/2+n/2+1 = n by omega] at ht
        refine ⟨?_,ht.accurate⟩
        simp only [limit,Nat.cast_one,norm_pow]
        exact pow_le_one₀ (norm_nonneg _) hx

theorem levelBound (n k : ℕ) (h : n < 2^k) : levels n ≤ k := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    rw [levels,ite_eq_left (by omega)]
  | succ k ih =>
    rw [levels,pow_succ] at *
    split
    · omega
    · exact Nat.succ_le_succ (ih (n/2) (by omega))

end
end Rectangles.Analysis.Digits.Cached
