import FastAdaptiveLayout
import FastOnlineJobs
import FastOnlineArith
namespace Rectangles.Analysis.Digits.Fast.Online
open Line Line.Fixed Safe Far Level Transfer
open Nodal (orders)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}

def indexCap (N : ℕ) := N.sqrt+N.sqrt*N.sqrt
def stepCap (N : ℕ) := tagCap N + (tagCap N+tagCap N)*N.sqrt
def spanCap (N : ℕ) := phaseCap N (indexCap N) (stepCap N)
def componentCap (N : ℕ) :=
  let v := spanCap N
  max v ((v*v+v*v)+(v*v+v*v))
def divCap (N z : ℕ) :=
  let v := componentCap N
  2*((z*v+z*v)*(indexCap N+1)) + (4*(N.sqrt+1))*(v*v+v*v)

theorem divideBound {u v : VecZ} (hu : mag u ≤ n) (hv : mag v ≤ componentCap N)
    (hi : i ≤ indexCap N+1) (hj : j ≤ N.sqrt+1) :
    mag (Center.divideRound u v i j) ≤ divCap N n + divCap N n := by
  have h := ratioCap hu hv
  have ht := prod (prod (show (4:ℤ).natAbs ≤ 4 from le_rfl)
    (show (j:ℤ).natAbs ≤ N.sqrt+1 from hj)) h.2.2
  have hx : (i:ℤ).natAbs ≤ indexCap N+1 := hi
  exact Nat.add_le_add (near (prod h.1 hx) ht) (near (prod h.2.1 hx) ht)

theorem rowPos {z : Row} (hz : GoodRow N z) (hk : k ≤ z.last) :
    Line.index z k ≤ indexCap N ∧ (z.base+z.delta*k).natAbs ≤ stepCap N := by
  obtain ⟨hu,hv,hl,hb,hd⟩ := hz
  exact ⟨Nat.add_le_add hu (Nat.mul_le_mul hv (hk.trans hl)),
    plus hb (prod hd (show (k:ℤ).natAbs ≤ N.sqrt from hk.trans hl))⟩

theorem termBound {z : Row} (hs : s < grid N) (hz : GoodRow N z) (hk : k ≤ z.last)
    (p : Bool) (d : ℕ) (u : Center.Scales) :
    let a := mag (Center.choose u d)
    mag (Center.nearestTerm u N s (denominator N) z p d k) ≤ divCap N a + divCap N a := by
  have pos := rowPos hz hk
  let v := Series.rawPhase N s (denominator N) (Line.index z k) (z.base+z.delta*k)
  have hc : mag v ≤ spanCap N := phaseBound hs pos.1 pos.2
  have hv : mag (Center.component v d) ≤ componentCap N := by
    unfold Center.component
    split
    · exact hc.trans (le_max_left ..)
    · exact le_trans (Nat.add_le_add (minus (prod (left hc) (left hc)) (prod (right hc) (right hc)))
        (plus (prod (left hc) (right hc)) (prod (right hc) (left hc)))) (le_max_right ..)
  intro a
  unfold Center.nearestTerm Center.compute
  dsimp only
  split
  · exact divideBound le_rfl hv (Nat.le_succ_of_le pos.1) (Nat.le_succ _)
  · exact divideBound le_rfl hv (Nat.succ_pos _) (Nat.succ_pos _)

def packetCap (n : ℕ) (h : Fin n → Fin orders) (N d : ℕ) (K : Center.Kernel) (T : Series.Tables) :=
  let v := 3*(indexCap N+1)*seriesCap n h T.plain + 3*N.sqrt*seriesCap n h T.weighted
  let scale := 3*((Center.size N (denominator N)*1)^d+1)*1
  let a := divCap N (mag (Center.choose K.weights d))
  3*scale*v + (a+a) + 3*scale*v

theorem weightBound (hi : i ≤ n) (p : Bool) (N : ℕ) :
    (Interp.weight N p i).cap ≤ n+1 := by
  cases p
  · exact Nat.succ_pos _
  · exact Nat.le_succ_of_le hi

theorem slopeBound {z : Row} (hz : GoodRow N z) (p : Bool) :
    (Interp.slopeZ N p z).cap ≤ N.sqrt := by
  cases p
  · exact Nat.zero_le _
  · exact hz.2.1

theorem packetBound {z : Row} (hs : s < grid N) (hz : GoodRow N z) (p : Bool)
    (h : Fin n → Fin orders) (d : ℕ) (u : Center.Scales) (T : Series.Tables) :
    let K := Center.constants N (denominator N) u
    Interp.packetLimit n h N d p z (Center.fetch K N s (denominator N) z p d T).data ≤
      packetCap n h N d K T := by
  let key := Series.request N s (denominator N) z
  have hk : key.atTerm ≤ z.last := min_le_left _ _
  have hx := weightBound (rowPos hz hk).1 p N
  have hy := slopeBound hz p
  have ht (a : Series.Address) :=
    Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hx) (fetchCap n h T.plain a))
      (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hy) (fetchCap n h T.weighted a))
  intro K
  simp only [K,Interp.packetLimit,Center.fetch,Series.pairEq,Center.termEq,packetCap]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (ht key.left))
    (termBound hs hz hk p d u)) (Nat.mul_le_mul_left _ (ht key.right))

def rotateCap (n : ℕ) (h : Fin n → Fin orders) (N : ℕ) (T : RowTables) :=
  max (packetCap n h N 2 T.kernel T.second) (packetCap n h N 1 T.kernel T.first)

theorem regBound {z : Row} (hs : s < grid N) (hz : GoodRow N z)
    (n m : ℕ) (p : Bool) (T : RowTables) :
    Regular.limit n N s m p z (takePowers T.powers z.last n).data ≤ regularCap n N m T := by
  have hx := Nat.mul_le_mul_left (3*8) (phaseBound hs hz.1 (hz.2.2.2.1.trans
    (Nat.le_add_right _ (tagCap N))))
  have hy := Nat.mul_le_mul_left (3*8) (phaseBound hs hz.2.1 hz.2.2.2.2)
  have hu := weightBound hz.1 p N
  have ht := slopeBound hz p
  have hv (i : ℕ) (hi : i < n+1) :
      (takePowers T.powers z.last n).data.getD i 0 ≤ square id T.powers := by
    rw [takePowers,tabulateEq _ _ hi]
    exact sqGet (f:=id) (a:=0) rfl T.powers i (z.last+1)
  unfold Regular.limit regularCap
  dsimp only
  apply totalMono
  intro j hj
  apply Nat.mul_le_mul_left
  apply totalMono
  intro i hi
  dsimp only
  have hh := Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hu) (hv i (by omega)))
    (Nat.mul_le_mul (Nat.mul_le_mul_left 3 ht) (hv (i+1) (by omega)))
  refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_)))) hh
  · exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hy) _
  · exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hx) _

