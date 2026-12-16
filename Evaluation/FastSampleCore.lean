import FastLeafExp
import FastCatalogBits
import LineRegular

namespace Rectangles.Analysis.Digits.Fast
open Line Line.Fixed Line.ZTransform

namespace LeafBank
variable {k : ℕ}

-- The two tests use integer arithmetic only. Equality at a tie is governed by nearest.
def stable (g : ℕ) (u : ℤ) : Bool :=
  decide (nearest (u-1) (2^g) = nearest (u+1) (2^g))

def probe (b g : ℕ) (u : Code) : VecZ × Bool :=
  let v := u.eval (b+g)
  (shrink (2^g) v,stable g v.1 && stable g v.2)

theorem probeBound {u : Code} {z : ℂ} (h : Good u z) (b : ℕ) (hg : 2 ≤ k) :
    ‖unpack b (probe b k u).1 - z‖ ≤ stepSize b := by
  simp only [probe,shrinkEq b k]
  apply rounded
  apply (h.accurate _).trans
  have hh : 4*1 ≤ 2^k := (show 4*1 = 2^2 by decide).le.trans
    (Nat.pow_le_pow_right (by decide) hg)
  simpa using precisionStep b k 1 hh

end LeafBank

namespace RegData

def denom (N : ℕ) := 16 * Short.radius N
def point (n N i : ℕ) := divide (Digits.phase n i) (denom N)

def remainder (n N : ℕ) (w : Bool) (i : ℕ) :=
  let t := point n N i
  let v := LeafBank.expCode t
  let h := inv (denom N) t
  let q := 2*denom N
  if w then sub (momentAt q v) (mul h h) else add (geomAt q v) h

def sample (n N : ℕ) (w : Bool) (i : ℕ) :=
  let b := Catalogue.sampleWidth n N
  (LeafBank.probe b (b+16) (remainder n N w i)).1

end RegData
end Rectangles.Analysis.Digits.Fast
