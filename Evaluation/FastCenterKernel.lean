import FastPoleCenter
import FastRowCode
import FastCenterTerm
import FastCenterSetup
namespace Rectangles.Analysis.Digits.Fast.Center
open Line Line.Fixed Safe Far Line.ZTransform
open Series (Counted asC rawPhase factor)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s b k d j m i : ℕ} {w p : Bool}

theorem kernelSpec (hn : 2 ≤ N) (x : ℤ) (hm : 0 < m) (r : Row) (ha : 0 < r.start)
    (p : Bool) (hd : d = 1 ∨ d = 2) (k b : ℕ) :
    let v := (evaluateTerm (init N m b) x r p d k).run 0
    v.2 ≤ 33 ∧
    ‖unpack b v.1 - Line.atIndex (Nodal.α N ((x:ℝ)/m) r) (Nodal.β N ((x:ℝ)/m) r)
        (wt N p r.start) (Line.slope N p r) d k‖ ≤ stepSize b := by
  simp only [init,setupEq,termEq,Nat.zero_add]
  exact ⟨by split <;> decide,nearestError hn x hm r ha p hd k b⟩

end Rectangles.Analysis.Digits.Fast.Center
