import FastSeriesPhase
import DigitInverse
namespace Rectangles.Analysis.Digits.Fast.Series
open Line Line.Fixed Safe Far
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N m d j n : ℕ}


open Line.ZTransform

def power (a : Code) : ℕ → Code
  | 0 => num 1
  | d+1 => mul (power a d) a

theorem powerGood {a : Code} {z : ℂ} (h : Good a z) (d : ℕ) :
    Good (power a d) (z^d) := by
  induction d with
  | zero => simpa [power] using (goodNum 1)
  | succ d ih =>
    rw [power,pow_succ]
    exact ih.product h

def coefficient (N : ℕ) (p : Bool) (b : ℕ) :=
  if p then divide (num b) N.sqrt else num 1

theorem coefficientGood (hN : 2 ≤ N) (p : Bool) (b : ℕ) :
    Good (coefficient N p b) (wt N p b) := by
  have hs : 0 < N.sqrt := Nat.sqrt_pos.mpr (by omega)
  cases p
  · simpa [coefficient,wt] using goodNum 1
  · simpa [coefficient,wt] using (goodNum b).divideNat hs

def centerCode (N : ℕ) (x : ℤ) (m : ℕ) (r : Row) (p : Bool) (d k : ℕ) :=
  let b := Line.index r k
  let u := r.base+r.delta*k
  mul (coefficient N p b) (power (inv N (phaseCode N x m b u)) d)

theorem centerGood (hN : 2 ≤ N) (x : ℤ) (hm : 0 < m) (r : Row) (hr : 0 < r.start)
    (p : Bool) (d k : ℕ) :
    Good (centerCode N x m r p d k)
      (Line.atIndex (Nodal.α N ((x:ℝ)/m) r) (Nodal.β N ((x:ℝ)/m) r)
        (wt N p r.start) (Line.slope N p r) d k) := by
  have hi : 0 < Line.index r k := by unfold Line.index; omega
  let z := Nodal.phaseAt N ((x:ℝ)/m) (Line.index r k) (r.base+r.delta*k)
  have hlo : 1/(N:ℝ) ≤ ‖z‖ := Nodal.minPhase hN _ hi _
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hlo
  have hu : ‖z⁻¹‖ ≤ (N:ℝ) := by
    rw [norm_inv]
    exact (inv_le_comm₀ hp hn).mpr (by simpa [one_div] using hlo)
  have hc := (phaseGood N x hm (Line.index r k) (r.base+r.delta*k)).inverse
    (norm_pos_iff.mp hp) hu
  have hw : wt N p r.start + Line.slope N p r * k = wt N p (Line.index r k) := by
    cases p <;> simp [wt,Line.slope,Line.index]
    ring
  rw [Line.atIndex,Nodal.affine,← inv_pow,hw]
  exact (coefficientGood hN p _).product (powerGood hc d)

end Rectangles.Analysis.Digits.Fast.Series
