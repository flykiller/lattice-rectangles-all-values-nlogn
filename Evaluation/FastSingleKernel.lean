import DigitProgram
import DigitPoint
import FastInterpInterval
import FastSingleCore
import FastSinglePoint
namespace Rectangles.Analysis.Digits.Fast.Single
open Line Line.Fixed Safe Far Level
open Interp (Answer)
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
variable {N s b i c k : ℕ} {w p : Bool}


theorem sourceEq (N s i : ℕ) (w : Bool) :
    Nodal.source N (Line.angle N s) w i =
      if w then moment (safePoint N s^i) else geom (safePoint N s^i) := by
  have he : Nodal.turns N (Line.angle N s) i = turns N s i := by
    unfold Nodal.turns Line.angle turns; ring
  have ha : Complex.exp (rawPhase N (Line.angle N s) i) = safePoint N s ^ i := by
    rw [← Nodal.phaseEq _ _ _ 0,← Line.phaseEq _ _ _ 0,Nodal.phaseAt,Line.phaseAt,he]
  simp only [Nodal.source,Line.kernel,ha]

theorem queryError (hn : 2 ≤ N) (s b : ℕ) (hi : i ≤ k) (w : Bool) :
    ‖unpack b (query N s b i w (build N k (needed N b))) -
      Nodal.source N (Line.angle N s) w i‖ ≤ stepSize b := by
  rw [sourceEq,query]
  split
  · rename_i h; subst i; cases w <;> simp [geom,moment,unpackZero,small]
  · rename_i h
    have hj : 0 < i := Nat.pos_of_ne_zero h
    obtain ⟨he,hu⟩ := Digits.pointNorm hn s
    have ht := he.trans_lt hu
    have hp := pow_lt_one₀ (norm_nonneg _) ht hj.ne'
    have hv : ‖safePoint N s^i‖ < 1 := by rwa [norm_pow]
    have hx : safePoint N s^i ≠ 1 := by intro hf; rw [hf,norm_one] at hv; exact hv.false
    have hc : ‖(1-safePoint N s^i)⁻¹‖ ≤ ((2*N:ℕ):ℝ) := by
      have hr : 1-boosted N^i ≤ ‖1-safePoint N s^i‖ := by
        simpa only [norm_one,norm_pow,he] using norm_sub_norm_le (1:ℂ) (safePoint N s^i)
      rw [norm_inv,Nat.cast_mul,Nat.cast_ofNat]
      rw [he] at hp
      exact (inv_anti₀ (sub_pos.mpr hp) hr).trans (capSize hn hj).2
    dsimp only
    rw [readEq _ _ _ hi,frozenEq _ _ _ (exactPoint N s i) rfl]
    have hg := (Digits.Cached.saveGood (pointValid hn s i) (needed N b)).kernel hx hc
    cases w
    · exact hg.1.accurate _
    · exact hg.2.accurate _

end Rectangles.Analysis.Digits.Fast.Single
