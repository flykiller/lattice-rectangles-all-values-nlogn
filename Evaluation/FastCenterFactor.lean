import FastPoleCenter
import FastPoleCore
import FastCenterRound
namespace Rectangles.Analysis.Digits.Fast.Center
open Line Line.Fixed Safe Far Line.ZTransform
open Series (Counted asC rawPhase factor)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s b k d j m i : ℕ} {w p : Bool}

theorem componentEq (v : VecZ) (hd : d = 1 ∨ d = 2) :
    asC (component v d) = asC v ^ d := by
  rcases hd with rfl|rfl
  · simp [component]
  · have h := timesEq 0 0 v v
    simpa [scaleCast,pow_two,component] using h

theorem rawLower (N : ℕ) (x : ℤ) (hm : 0 < m) (i : ℕ) (u : ℤ) :
    (i:ℝ) ≤ ‖asC (rawPhase N x m i u)‖ := by
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  have he : i ≤ i*(2*Nat.clog 2 (N+2)+69)*m :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ hm)
  simp only [asC,Series.rawPhase,Int.cast_neg,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_ofNat,
    abs_neg,abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)*(2*Nat.clog 2 (N+2)+69)*m)]
  exact_mod_cast he

theorem multiplier (hn : 2 ≤ N) (x : ℤ) (hm : 0 < m) (hi : 0 < i)
    (u : ℤ) (p : Bool) (hd : d = 1 ∨ d = 2) :
    ‖wt N p i / asC (rawPhase N x m i u)^d‖ ≤ 1 := by
  have hh := rawLower N x hm i u
  have ho : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hv := ho.trans hh
  have hs : (1:ℝ) ≤ N.sqrt := by exact_mod_cast (show 1 ≤ N.sqrt from Nat.sqrt_pos.mpr (by omega))
  have hw : ‖wt N p i‖ ≤ i := by
    cases p
    · simpa [wt] using ho
    · simpa [wt,norm_div] using (div_le_self (by positivity : 0 ≤ (i:ℝ)) hs)
  rw [norm_div,norm_pow,div_le_one (by have := lt_of_lt_of_le zero_lt_one hv; positivity)]
  refine (hw.trans hh).trans ?_
  rcases hd with rfl|rfl
  · simp
  · rw [pow_two]
    exact le_mul_of_one_le_right (zero_le_one.trans hv) hv

theorem computeEq (hn : 2 ≤ N) (x : ℤ) (hm : 0 < m) (hi : 0 < i)
    (u : ℤ) (p : Bool) (hd : d = 1 ∨ d = 2) (a : Scales) (b : ℕ) :
    compute a N x m i u p d =
      encode b (unpack (b+2) (choose a d) * (wt N p i / asC (rawPhase N x m i u)^d)) := by
  have hv : asC (component (rawPhase N x m i u) d) ≠ 0 := by
    rw [componentEq _ hd]
    exact pow_ne_zero _ (norm_pos_iff.mp ((by exact_mod_cast hi : (0:ℝ) < i).trans_le
      (rawLower N x hm i u)))
  have hs : 0 < N.sqrt := Nat.sqrt_pos.mpr (by omega)
  cases p
  · simp only [compute,Bool.false_eq_true,ite_false,divideRoundEq _ _ _ _ b (by decide : 0 < 1) hv,
      componentEq _ hd,wt,Nat.cast_one,div_one]
  · simp only [compute,ite_true,divideRoundEq _ _ _ _ b hs hv,componentEq _ hd,wt]

end Rectangles.Analysis.Digits.Fast.Center
