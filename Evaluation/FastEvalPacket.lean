import FastEvalLeaf
namespace Rectangles.Analysis.Digits.Fast.NodeEval
open Line Line.Fixed Safe Far Level Transfer Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N s b l r i m a d : ℕ} {w p : Bool}

open Interp
def inverseQ (N s m d a : ℕ) (u : Center.Scales) (r : Row) (left : Bool) :=
  let v := Series.rawPhase N s m r.step r.delta
  let z := if left then (-v.1,-v.2) else v
  (scaleBall N m a d u).product (Interp.recipZ (Center.component z d))

theorem invQValid (N s a : ℕ) (hm : 0 < m) (r : Row) (hd : d = 1 ∨ d = 2) (left : Bool) :
    let β := Nodal.β N (((s:ℝ)/m)) r
    Ball.Valid a (inverseQ N s m d a (Center.prepare N m a) r left)
      (((if left then -β else β)^d)⁻¹) := by
  let v := Series.rawPhase N s m r.step r.delta
  let z := if left then (-v.1,-v.2) else v
  have he : Nodal.β N (((s:ℝ)/m)) r = (Series.factor N m:ℂ)*asC v := by
    have hh := Series.rawPhaseEq N s hm r.step r.delta
    rw [Int.cast_natCast] at hh
    exact hh
  have hz : (if left then -Nodal.β N (((s:ℝ)/m)) r else Nodal.β N (((s:ℝ)/m)) r) =
      (Series.factor N m:ℂ)*asC z := by
    have hv : asC (-v.1,-v.2) = -asC v := by apply Complex.ext <;> simp [asC]
    cases left <;> simp [z,he,hv]
  have h := (scaleValid N m a hd).product (recipValid a (Center.component z d))
  dsimp only
  rw [hz,mul_pow,mul_inv,← inv_pow,← Center.componentEq z hd]
  exact h

def packetQ (n : ℕ) (h : Fin n → Fin orders) (N s m d a b c : ℕ) (p : Bool) (u : Bank n)
    (r : Row) (v : Series.Packet) : Ball :=
  let x := weight N p (Line.index r v.key.atTerm)
  let y := slopeZ N p r
  let f := v.key.offset
  let L := half n h N a b u (Series.opposite f) x y.neg v.left
  let R := half n h N a b u f x y v.right
  let g := inverseQ N s m d a (Center.prepare N m a) r
  (((g true).product L).plus (exactZ c v.term)).plus ((g false).product R)

theorem packetQValid (N s a c : ℕ) (hm : 0 < m) (p : Bool) (r : Row) (hd : d = 1 ∨ d = 2)
    (v : Series.Packet) :
    Ball.Valid a (packetQ orders id N s m d a (Words.rowBits N) c p (prepare orders N a) r v)
      (Series.value N d c (Nodal.β N (((s:ℝ)/m)) r) (wt N p r.start) (Line.slope N p r) v) := by
  have hx := weightValid a N p r v.key.atTerm
  have hy := slopeValid a N p r
  have hl := halfValid N (Series.opposite v.key.offset) v.left hx hy.neg
  rw [Series.oppositeEq] at hl
  have hr := halfValid N v.key.offset v.right hx hy
  exact (((invQValid N s a hm r hd true).product hl).plus (exactValid a c v.term)).plus
    ((invQValid N s a hm r hd false).product hr)


