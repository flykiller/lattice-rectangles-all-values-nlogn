import FastFieldCore
import FastFieldFrame
namespace Rectangles.Analysis.Digits.Fast.Fields
open Line Line.Fixed Safe Far Level Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k : ℕ} {w p : Bool}

open Regular (natZ natValid sumZ sumValid powerZ powerValid)


theorem triangleValid (b i : ℕ) (read : ℕ → VecZ) {u v : Ball} {x y : ℂ}
    (hu : Ball.Valid a u x) (hv : Ball.Valid a v y) :
    Ball.Valid a (triangleZ b u v i read)
      (∑ j ∈ range (i+1), (x^j*y^(i-j)*i.choose j) * unpack b (read j)) := by
  apply sumValid
  intro j _
  exact (((powerValid hu j).product (powerValid hv (i-j))).product (natValid a (i.choose j))).product
    (Interp.exactValid a b _)


theorem polesValid (b : ℕ) (v : Array AxisData) (l : Fin 3) {f : Frame} (e : Fin 2)
    {x y z : ℂ} (hx : Ball.Valid a f.x x) (hy : Ball.Valid a f.y y)
    (hi : Ball.Valid a f.inv z⁻¹) :
    Ball.Valid a (poles orders Build.Q b v l f e) (poleSum b v l x y z e) := by
  rw [poleSum,← inv_pow]
  apply (powerValid hi _).product
  apply sumValid
  intro i _
  rw [← inverseEq]
  exact (signedValid a _).product (triangleValid _ _ _ hx hy)



theorem regularValid (N b : ℕ) (w : Bool) (v : Array AxisData) (l : Fin 3)
    {f : Frame} {x y z : ℂ} (hx : Ball.Valid a f.x x) (hy : Ball.Valid a f.y y)
    (hz : Ball.Valid a f.z z) :
    Ball.Valid a (regular orders b v l f (model N a w))
      (regularSum b v l x y z (Nodal.regular w (growthR N))) := by
  apply sumValid
  intro i hi
  rw [regularCoeffEq _ _ hi]
  apply (Regular.readValid N a w hi).product
  apply (powerValid hz _).product
  apply sumValid
  intro j _
  exact (natValid a _).product (triangleValid _ _ _ hx hy)

end Rectangles.Analysis.Digits.Fast.Fields
