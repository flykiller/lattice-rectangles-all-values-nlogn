import FastTapeArithmetic
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape

open Width (scale limit scaleLo)
open Tensor (Cap capOne)
def integer (x : ℤ) := diff (lit x.toNat) (lit (-x).toNat)
def cosF (n t : ℕ) := plus (rot n t) (rot n (n-t))
def sinF (n t : ℕ) := times unit (diff (rot n (n-t)) (rot n t))
def realF (n N a i k t : ℕ) :=
  plus (lit (k*denom N)) (times (lit (2^a)) (plus (integer (2*axis N i)) (cosF n t)))
def imagF (n N a j t : ℕ) :=
  times (lit (2^a)) (plus (integer (2*axis N j)) (sinF n t))
def normF (x y : Form) := plus (times x x) (times y y)
def threshold (n N a i j k t : ℕ) :=
  diff (times (lit 16) (normF (realF n N a i k t) (imagF n N a j t))) (lit (denom N ^ 2))

theorem axisOK (hi : i ≤ 514*Short.radius N) (n : ℕ) :
    Verified (integer (2*axis N i)) (Width.scale n N) := by
  have ha : Cap (514*Short.radius N) (10+precision N) :=
    (show Cap 514 10 by unfold Cap; decide).times (Width.radiusCap N)
  have hh : (514:ℤ)*Short.radius N ≤ 2^(10+precision N) := by
    exact_mod_cast (show 514*Short.radius N ≤ 2^(10+precision N) from ha)
  have hp : Cap (2*axis N i).toNat (10+precision N) := by
    unfold Cap axis
    exact_mod_cast (show (((2*((i:ℤ)-257*Short.radius N)).toNat):ℤ) ≤ 2^(10+precision N) by omega)
  have hm : Cap (-(2*axis N i)).toNat (10+precision N) := by
    unfold Cap axis
    exact_mod_cast (show (((-(2*((i:ℤ)-257*Short.radius N))).toNat):ℤ) ≤ 2^(10+precision N) by omega)
  exact ((litOK hp).diffOK (litOK hm)).up (by have := scaleLo n N; omega)

theorem coordsOK {t : ℕ} (ht : t < n) (ha : a ≤ precision N)
    (hi : i ≤ 514*Short.radius N) (hj : j ≤ 514*Short.radius N) (hk : k ≤ N.sqrt) :
    Verified (realF n N a i k t) (5*Width.scale n N) ∧ Verified (imagF n N a j t) (5*Width.scale n N) := by
  have hs := scaleLo n N
  have hn := Nat.zero_lt_of_lt ht
  have hr : Cap n (Width.scale n N) := (show Cap n n from Nat.lt_two_pow_self.le).enlarge (by omega)
  have hv := litOK (show Cap (2^a) a from le_rfl)
  have hp := rotOK hn ht.le hr
  have hm := rotOK hn (Nat.sub_le n t) hr
  have hc := hp.plusOK hm
  have hg := unitOK.timesOK (hm.diffOK hp)
  have hk' : Cap k (precision N) :=
    hk.trans ((Nat.sqrt_le_self N).trans ((Nat.le_add_right _ 2).trans
      (Nat.le_pow_clog (by decide : 1 < 2) (N+2))))
  have hx := (litOK (hk'.times (Width.denomCap N))).plusOK
    (hv.timesOK ((axisOK hi n).plusOK hc))
  have hy := hv.timesOK ((axisOK hj n).plusOK hg)
  exact ⟨hx.up (by omega),hy.up (by omega)⟩

theorem thresholdOK {t : ℕ} (ht : t < n) (ha : a ≤ precision N)
    (hi : i ≤ 514*Short.radius N) (hj : j ≤ 514*Short.radius N) (hk : k ≤ N.sqrt) :
    Verified (threshold n N a i j k t) (50*Width.scale n N) := by
  obtain ⟨x,y⟩ := coordsOK ht ha hi hj hk
  have hs := scaleLo n N
  have hsq : Cap (denom N ^ 2) (8+precision N+(8+precision N)) := by
    rw [pow_two]
    exact (Width.denomCap N).times (Width.denomCap N)
  have hnorm := (x.timesOK x).plusOK (y.timesOK y)
  have h := ((litOK (show Cap 16 4 by unfold Cap; decide)).timesOK hnorm).diffOK (litOK hsq)
  exact h.up (by omega)

