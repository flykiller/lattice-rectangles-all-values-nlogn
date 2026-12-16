import FastPoleCore
import FastInterpScale
namespace Rectangles.Analysis.Digits.Fast.Interp
open Line Line.Fixed Safe Far Finset
open Series (asC Fraction)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s n k d b : ℕ}

open Nodal (orders)
open Level
variable {a c : ℕ} {w p : Bool}


theorem halfValid (N : ℕ) (f : Fraction) (v : Series.Tail) {x y : Ball} {z t : ℂ}
    (hx : Ball.Valid a x z) (hy : Ball.Valid a y t) :
    Ball.Valid a (half orders id N a (Words.rowBits N) (prepare orders N a) f x y v)
      (Series.interpret N (Series.val f) z t v) :=
  (hx.product (columnValid N a f v.plain)).plus (hy.product (columnValid N a f v.weighted))

theorem packetValid (N s a c : ℕ) (p : Bool) (r : Row) (hd : d = 1 ∨ d = 2)
    (v : Series.Packet) :
    Ball.Valid a (packet orders id N s d a (Words.rowBits N) c p (prepare orders N a) r v)
      (Series.value N d c (Nodal.β N (Line.angle N s) r) (wt N p r.start) (Line.slope N p r) v) := by
  have hx := weightValid a N p r v.key.atTerm
  have hy := slopeValid a N p r
  have hl := halfValid N (Series.opposite v.key.offset) v.left hx hy.neg
  rw [Series.oppositeEq] at hl
  have hr := halfValid N v.key.offset v.right hx hy
  exact (((invValid N s a r hd true).product hl).plus (exactValid a c v.term)).plus
    ((invValid N s a r hd false).product hr)

end Rectangles.Analysis.Digits.Fast.Interp
