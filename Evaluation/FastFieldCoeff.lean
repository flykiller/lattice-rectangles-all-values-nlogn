import FastCatalogArithmetic
import FastFieldCore
import FastPartsInterval
namespace Rectangles.Analysis.Digits.Fast.Fields
open Line Line.Fixed Safe Far Level Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k : ℕ} {w p : Bool}

open Regular (natZ natValid sumZ sumValid powerZ powerValid)
open Polynomial



theorem regularCoeffEq (N : ℕ) (w : Bool) (hi : i < orders) :
    (Nodal.regular w (growthR N)).coeff i = Regular.coeff N w i := by
  rw [Regular.regularEq,finsetSum_coeff]
  simp [hi]

end Rectangles.Analysis.Digits.Fast.Fields
