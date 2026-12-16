import FastRegDomain
import FastRegRowBound

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Online
open TransferWidth (Scalar)
variable {L N s : ℕ} {r : Row}

theorem eligible (hN : 0 < N) (hs : s < grid N) (hr : GoodRow N r)
    (hl : 16 ≤ L) (hp : precision N + 1 ≤ L) : Geometry L N s r := by
  have ht := tagFits hl hp
  have htag (x : ℤ) (hx : x.natAbs ≤ tagCap N + tagCap N) : Scalar (6*L) x := by
    rw [Scalar,CyclicRow.Width.Small,← Int.natCast_natAbs]
    exact_mod_cast hx.trans ht
  obtain ⟨hb,hw,_,hx,hy⟩ := hr
  exact ⟨by omega, gridFits hp, hs.le.trans (gridFits hp), sqrtFits (by omega),
    Nat.sqrt_pos.mpr hN, by change precision N ≤ L; omega, hb, hw, htag _ (by omega), htag _ hy⟩

#print axioms eligible
end Rectangles.Analysis.Digits.Fast.RegularCount
