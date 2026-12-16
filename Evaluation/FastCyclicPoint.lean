import FastCyclicBits
import FastCyclicRound
namespace Rectangles.Analysis.Digits.Fast.CyclicRow
open Line Line.Fixed Safe Far Finset 
open Nodal (orders)
open scoped ComplexConjugate IntermediateField
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
variable {N n i j k d b m a : ℕ}

abbrev PairZ := Code × Code

structure Rep (n D : ℕ) (u : PairZ) (z : ℂ) : Prop where
  re : Exact n u.1 (z.re*D)
  im : Exact n u.2 (z.im*D)

variable {u : PairZ} {z : ℂ}

def square (u : PairZ) : PairZ :=
  (sub (sq u.1) (sq u.2),mul (num 2) (mul u.1 u.2))

theorem Rep.squareEq (h : Rep n d u z) : Rep n (d^2) (square u) (z^2) := by
  constructor
  · have he := h.re.sqEq.minus h.im.sqEq
    convert he using 1
    · rfl
    rw [pow_two z,Complex.mul_re,Nat.cast_pow]
    ring
  · have he := (natural n 2).times (h.re.times h.im)
    convert he using 1
    · rfl
    rw [pow_two z,Complex.mul_im,Nat.cast_pow,Nat.cast_ofNat]
    ring

def mag (u : PairZ) := add (sq u.1) (sq u.2)
theorem Rep.magEq (h : Rep n d u z) : Exact n (mag u) ((‖z‖*(d:ℝ))^2) := by
  convert h.re.sqEq.plus h.im.sqEq using 1
  · rfl
  rw [mul_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

def keep (n d : ℕ) (u : PairZ) := leCode n (num (d^2)) (mul (num 16) (mag u))

theorem keepEq (hn : 0 < n) (hd : 0 < d) (h : Rep n d u z) :
    keep n d u = true ↔ 1/4 ≤ ‖z‖ := by
  rw [keep,leEq hn (natural n _) ((natural n _).times h.magEq)]
  push_cast
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [show 16*(‖z‖*(d:ℝ))^2 = (4*‖z‖*(d:ℝ))^2 by ring,
    sq_le_sq₀ hd'.le (by positivity)]
  conv_lhs => lhs; rw [← one_mul (d:ℝ)]
  rw [mul_le_mul_iff_of_pos_right hd']
  constructor <;> intro t <;> linarith

def denom (N : ℕ) := 256*Short.radius N
def axis (N i : ℕ) := (i:ℤ)-257*(Short.radius N:ℤ)
def coord (n N a i j k t : ℕ) : PairZ :=
  let v := num (2^a)
  (add (num (k*denom N)) (mul v (add (intCode (2*axis N i)) (cosine n t))),
   mul v (add (intCode (2*axis N j)) (sine n t)))

theorem denomPos (N : ℕ) : 0 < denom N := by unfold denom Short.radius; positivity

theorem coordEq (N a i j k : ℕ) (t : Fin orders) :
    Rep orders (denom N) (coord orders N a i j k t.val) (Words.coords N a i j t + k) := by
  have hr : (Short.radius N:ℝ) = growthR N := Line.radEq N
  have hp : 0 < growthR N := by rw [←hr]; unfold Short.radius; positivity
  have hx (s : ℕ) : Line.decode N s = axis N s := rfl
  constructor
  · have he := (natural orders (k*denom N)).plus ((natural orders (2^a)).times
      ((integral orders (2*axis N i)).plus (cosineEq t.isLt)))
    convert he using 1
    · rfl
    simp only [Words.coords,Nodal.nodes,Nodal.fixed,Line.lattice,
      Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.natCast_re]
    simp [Line.mesh,hx,denom,hr]
    field_simp
    ring
  · have he := (natural orders (2^a)).times
      ((integral orders (2*axis N j)).plus (sineEq t.isLt))
    convert he using 1
    · rfl
    simp only [Words.coords,Nodal.nodes,Nodal.fixed,Line.lattice,
      Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_im]
    simp [Line.mesh,hx,denom,hr]
    field_simp
    ring

