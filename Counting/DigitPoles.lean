import DigitSum
import DigitPhase

namespace Rectangles.Analysis.Digits
open Poles
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def first (w : Bool) (a j d v : ℕ) : Code :=
  if d ∣ a then
    if d ∣ j then
      if w then sub (divide (num j) (12*a^2)) (divide (num 1) (12*j))
      else sub (divide (neg (num 1)) (2*a)) (divide (num 1) (2*j))
    else if w then divide (mul (neg (num j)) (momentAt (2*d) (phase d (v*j)))) (a^2)
      else divide (geomAt (2*d) (phase d (v*j))) a
  else if d ∣ j then
    if w then divide (momentAt (2*d) (phase d (v*a))) j
    else divide (geomAt (2*d) (phase d (v*a))) j
  else num 0

def second (w : Bool) (a j d v : ℕ) : Code :=
  if d ∣ a then
    if d ∣ j then
      if w then divide (neg (num 1)) (2*a^2) else divide (num 1) (a*j)
    else if w then divide (geomAt (2*d) (phase d (v*j))) (a^2) else num 0
  else num 0

noncomputable section
variable {a j d : ℕ} {u : U d}

theorem kernels (hd : 0 < d) (hj : ¬d ∣ j) (u : U d) :
    Good (geomAt (2*d) (phase d (val u*j))) (geom (primitivePhase u ^ j)) ∧
    Good (momentAt (2*d) (phase d (val u*j))) (moment (primitivePhase u ^ j)) := by
  have hh : primitivePhase u ^ j ≠ 1 :=
    mt ((primitivePhaseOrder hd u).pow_eq_one_iff_dvd j).mp hj
  rw [primitivePhase,← pow_mul] at hh ⊢
  exact (goodPhase hd _).kernel hh (phaseBound hd hh)

theorem goodFirst (ha : 0 < a) (hj : 0 < j) (hd : 0 < d) (u : U d) (w : Bool) :
    Good (first w a j d (val u)) (p1 w a j (primitivePhase u)) := by
  have hr := primitivePhaseOrder hd u
  rw [first,p1]
  simp only [hr.pow_eq_one_iff_dvd]
  split
  · split
    · split
      · simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_one] using
          ((goodNum j).divideNat (show 0 < 12*a^2 by positivity)).minus
            ((goodNum 1).divideNat (show 0 < 12*j by positivity))
      · simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
          ((goodNum 1).negate.divideNat (show 0 < 2*a by positivity)).minus
            ((goodNum 1).divideNat (show 0 < 2*j by positivity))
    · rename_i h
      obtain ⟨hg,hm⟩ := kernels hd h u
      split
      · simpa only [Nat.cast_pow] using
          ((goodNum j).negate.product hm).divideNat (show 0 < a^2 by positivity)
      · exact hg.divideNat ha
  · rename_i h
    obtain ⟨hg,hm⟩ := kernels hd h u
    split
    · split
      · exact hm.divideNat hj
      · exact hg.divideNat hj
    · simpa using goodNum 0

theorem goodSecond (ha : 0 < a) (hj : 0 < j) (hd : 0 < d) (u : U d) (w : Bool) :
    Good (second w a j d (val u)) (p2 w a j (primitivePhase u)) := by
  have hr := primitivePhaseOrder hd u
  rw [second,p2]
  simp only [hr.pow_eq_one_iff_dvd]
  split
  · split
    · split
      · simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_one] using
          (goodNum 1).negate.divideNat (show 0 < 2*a^2 by positivity)
      · simpa only [Nat.cast_mul,Nat.cast_one] using
          (goodNum 1).divideNat (show 0 < a*j by positivity)
    · rename_i h
      split
      · simpa only [Nat.cast_pow] using (kernels hd h u).1.divideNat (show 0 < a^2 by positivity)
      · simpa using goodNum 0
  · simpa using goodNum 0

end
end Rectangles.Analysis.Digits
