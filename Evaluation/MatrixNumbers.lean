import FastCatalogMatrix

/- A small integer certificate for the interpolation order. The nodes occur
   in opposite pairs. Each column's absolute coefficient sum can be bounded
   using only the 47 positive numerators. No native evaluation is required. -/
namespace Rectangles.Analysis.Digits.Fast.Catalogue.Mass
open Line
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def radii : List ℕ :=
  [8761,26272,43755,61188,78554,95831,113001,130046,146945,163679,
   180232,196582,212713,228607,244245,259611,274686,289455,303901,318007,
   331758,345138,358133,370728,382908,394662,405974,416833,427226,437143,
   446571,455500,463920,471823,479198,486038,492336,498083,503274,507904,
   511965,515455,518370,520705,522459,523629,524215]

def base : ℕ := 524288

def num (x : ℕ) : ℕ :=
  (base+x) * (radii.map fun y => if y = x then 1 else base*base+y*y).prod

def div (x : ℕ) : ℕ :=
  2*x * (radii.map fun y => if y = x then 1 else (x*x-y*y)+(y*y-x*x)).prod

def lower : ℕ := 2 * (radii.map fun x => num x / div x).sum

theorem certificate : 2^118 ≤ lower ∧ lower + 94 < 2^119 := by decide +kernel
end Rectangles.Analysis.Digits.Fast.Catalogue.Mass
