import FastFieldCore

namespace Rectangles.Analysis.Digits.Fast
namespace Online

def finishQuery (n q N s k l r b h : ℕ) (w p : Bool) (R : Regular.Bank) (T : Fields.Bank)
    (x : Single.Output × Single.Output) :=
  Fields.runWith n q N s h w p T (Parts.runWith n N s k l r b w p R x)

end Online
namespace Direct
open Series (Fraction)

def positive (v : Fraction) : Fraction :=
  if v.den = 0 then ⟨0,0,1⟩ else if v.den < 0 then ⟨-v.re,-v.im,-v.den⟩ else v

-- Keep the expensive branch lazy. Empty intervals require no bank access.
def checked (l r : ℕ) (value : Unit → Fraction) :=
  if l ≤ r then positive (value ()) else ⟨0,0,1⟩

end Direct
end Rectangles.Analysis.Digits.Fast
