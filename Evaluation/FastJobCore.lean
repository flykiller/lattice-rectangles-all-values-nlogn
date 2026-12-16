import FastChartCore
import FastRegDomain
import LineStrip

namespace Rectangles.Analysis
namespace Line
open Finset
def captures (S : Finset ℕ) (l : ℕ) (t : Tips) := match t with
  | .empty => S = ∅
  | .one a => S = {l+a}
  | .many a b c => Extremes S (l+a) (l+b) (l+c)

end Line

namespace Digits.Fast.Level
open Line Line.Fixed
def makeRow (x y : ℤ) (a b c : ℕ) : Row :=
  let u := nearest (x*a) y
  let v := nearest (x*b) y
  ⟨a,b-a,(c-a)/(b-a),u,v-u⟩

def translate (l : ℕ) : Tips → Tips
  | .empty => .empty
  | .one i => .one (l+i)
  | .many a b c => .many (l+a) (l+b) (l+c)

inductive Job where
  | empty
  | one (i : ℕ)
  | row (r : Row)

def job (x y : ℤ) : Tips → Job
  | .empty => .empty
  | .one i => .one i
  | .many a b c => .row (makeRow x y a b c)

def onGrid (N s : ℕ) := job s (denominator N)

def inCell (N s m : ℕ) := job (Strip.slopeNum N s m) (Strip.scale N m)

def dispatch (N s m : ℕ) : NearPacket → Job
  | .flat t => inCell N s m t
  | .box _ _ t => onGrid N s t

def leafJob (N s e : ℕ) (v : Slice) :=
  onGrid N s (translate (floorBlock (width N 2) e) v.tips)

end Digits.Fast.Level
end Rectangles.Analysis
