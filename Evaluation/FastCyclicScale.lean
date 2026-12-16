import FastPoleArithmetic
import FastCyclicSearch
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Width
open Line Line.Fixed Line.ZTransform
open Tensor (Cap capOne capTwo capFour)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N n i j a b k t d w B e f r m : ℕ} {u v : Code}

def scale (n N : ℕ) := (n+1)*(precision N+32)
def limit (n N : ℕ) := 700*scale n N*(4*n+1)

theorem scaleLo (n N : ℕ) : precision N+32+n ≤ scale n N := by
  unfold scale
  rw [Nat.succ_mul,Nat.mul_add]
  omega

theorem limitLo (h : e+3 ≤ 700*scale n N) :
    (e+1)*(4*n)+e+3 ≤ limit n N := by
  rw [limit,Nat.mul_succ]
  have := Nat.mul_le_mul_right (4*n) (show e+1 ≤ 700*scale n N by omega)
  omega

theorem denomCap (N : ℕ) : Cap (denom N) (8+precision N) :=
  (show Cap 256 8 by unfold Cap; decide).times (radiusCap N)

theorem factorCap (n N : ℕ) : Cap (factor n N) (scale n N) := by
  have hn : Cap n n := Nat.lt_two_pow_self.le
  have hc : Cap ((2*Short.radius N)^n) ((1+precision N)*n) := by
    unfold Cap
    rw [pow_mul]
    exact Nat.pow_le_pow_left (capTwo.times (radiusCap N)) _
  apply (hc.times (capTwo.times hn)).enlarge
  unfold scale
  rw [Nat.succ_mul,Nat.mul_add,Nat.add_mul,one_mul,Nat.mul_comm (precision N) n]
  omega

theorem axisCap (hi : i ≤ 514*Short.radius N) (n : ℕ) :
    Budget (intCode (2*axis N i)) (scale n N) := by
  have ha : Cap (514*Short.radius N) (10+precision N) :=
    (show Cap 514 10 by unfold Cap; decide).times (radiusCap N)
  have he : |2*axis N i| ≤ (2:ℤ)^(10+precision N) := by
    have hh : (514:ℤ)*Short.radius N ≤ 2^(10+precision N) := by
      exact_mod_cast (show 514*Short.radius N ≤ 2^(10+precision N) from ha)
    rw [abs_le,axis]
    omega
  exact (signed he).widen (by have := scaleLo n N; omega)

structure Pair (x : PairZ) (e : ℕ) : Prop where
  re : Budget x.1 e
  im : Budget x.2 e

variable {x : PairZ}

theorem coordCap (hn : 0 < n) (ha : a ≤ precision N)
    (hi : i ≤ 514*Short.radius N) (hj : j ≤ 514*Short.radius N) (hk : k ≤ N.sqrt) (t : ℕ) :
    Pair (coord n N a i j k t) (5*scale n N) := by
  have hs := scaleLo n N
  have hr : Cap n (scale n N) := (show Cap n n from Nat.lt_two_pow_self.le).enlarge (by omega)
  have hv := lit (show Cap (2^a) a from le_rfl)
  have hc := (rot hn hr t).plus (rot hn hr (n-t))
  have hg := unit.times ((rot hn hr (n-t)).minus (rot hn hr t))
  have hk' : Cap k (precision N) :=
    hk.trans ((Nat.sqrt_le_self N).trans ((Nat.le_add_right _ 2).trans
      (Nat.le_pow_clog (by decide : 1 < 2) (N+2))))
  have hx := (lit (hk'.times (denomCap N))).plus
    (hv.times ((axisCap hi n).plus hc))
  -- Multiplying by the imaginary unit uses a separate guard.
  have hy := hv.times ((axisCap hj n).plus hg)
  exact ⟨hx.widen (by omega),hy.widen (by omega)⟩

theorem Pair.magCap (hx : Pair x e) : Budget (mag x) (4*e+18) :=
  (((hx.re.times hx.re).plus (hx.im.times hx.im))).widen (by omega)

theorem Pair.squared (hx : Pair x e) : Pair (square x) (4*e+15) :=
  ⟨((hx.re.times hx.re).minus (hx.im.times hx.im)).widen (by omega),
   ((lit capTwo).times (hx.re.times hx.im)).widen (by omega)⟩

theorem Pair.widen (hx : Pair x e) (h : e ≤ f) : Pair x f :=
  ⟨hx.re.widen h,hx.im.widen h⟩

