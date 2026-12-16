import FastPoleCenter
import FastCenterFactor
namespace Rectangles.Analysis.Digits.Fast.Center
open Line Line.Fixed Safe Far Line.ZTransform
open Series (Counted asC rawPhase factor)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s b k d j m i : ℕ} {w p : Bool}

theorem computeGood (hn : 2 ≤ N) (x : ℤ) (hm : 0 < m) (hi : 0 < i)
    (u : ℤ) (p : Bool) (hd : d = 1 ∨ d = 2) (b : ℕ) :
    ‖unpack b (compute (prepare N m b) N x m i u p d) -
      wt N p i * ((Nodal.phaseAt N ((x:ℝ)/m) i u)^d)⁻¹‖ ≤ stepSize b := by
  rw [computeEq hn x hm hi u p hd _ b,Series.rawPhaseEq N x hm]
  apply rounded
  let v := wt N p i / asC (rawPhase N x m i u)^d
  let y := ((factor N m:ℂ)⁻¹)^d
  have he : wt N p i * (((factor N m:ℂ)*asC (rawPhase N x m i u))^d)⁻¹ = y*v := by
    simp only [y,v,mul_pow,inv_pow,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he,← sub_mul,norm_mul]
  have h := mul_le_mul (seedGood N m b hd) (multiplier hn x hm hi u p hd) (norm_nonneg _) (small _)
  exact h.trans_eq (by rw [stepSize,stepSize,pow_add]; ring)

theorem nearestError (hn : 2 ≤ N) (x : ℤ) (hm : 0 < m) (r : Row) (ha : 0 < r.start)
    (p : Bool) (hd : d = 1 ∨ d = 2) (k b : ℕ) :
    ‖unpack b (nearestTerm (prepare N m b) N x m r p d k) -
      Line.atIndex (Nodal.α N ((x:ℝ)/m) r) (Nodal.β N ((x:ℝ)/m) r)
        (wt N p r.start) (Line.slope N p r) d k‖ ≤ stepSize b := by
  have hi : 0 < Line.index r k := by unfold Line.index; omega
  have hw : wt N p r.start + Line.slope N p r * k = wt N p (Line.index r k) := by
    cases p <;> simp [wt,Line.slope,Line.index]
    ring
  rw [Line.atIndex,Nodal.affine,hw]
  exact computeGood hn x hm hi (r.base+r.delta*k) p hd b

-- One scale read in addition to the sixteen reads of the two tail tables.
def run (a : Scales) (N : ℕ) (x : ℤ) (m : ℕ) (r : Row) (p : Bool) (d : ℕ)
    (T : Series.Tables) : Counted Series.Packet :=
  let q := Series.request N x m r
  let u := Series.pair T q.left
  let v := Series.pair T q.right
  let t := nearestTerm a N x m r p d q.atTerm
  ⟨⟨q,u.data,t,v.data⟩,u.reads+v.reads+1⟩

end Rectangles.Analysis.Digits.Fast.Center
