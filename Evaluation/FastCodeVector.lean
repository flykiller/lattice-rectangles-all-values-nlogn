import DigitPhase
namespace Rectangles.Analysis.Digits.Fast.Series
open Line Line.Fixed
theorem vectorGood (u : VecZ) : Good (vector u) (asC u) := by
  constructor
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [vector,asC,Nat.cast_add]
    rw [← Int.cast_abs,← Int.cast_abs,← Int.natCast_natAbs,← Int.natCast_natAbs]
    simp only [Int.cast_natCast,le_refl]
  · intro b
    have he : unpack b ((vector u).eval b) = asC u := by
      apply Complex.ext <;> simp [vector,asC,unpack]
    rw [he,sub_self,norm_zero]
    exact small _

end Rectangles.Analysis.Digits.Fast.Series
