import FastCodeVector
namespace Rectangles.Analysis.Digits.Fast.LeafBank
open Line Line.Fixed
open Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}

open Seeds (iterate steps seedArg)
variable {u : Code} {z : ℂ}

def initial (u : Code) (k : ℕ) :=
  (add (num 1) (divide u (2^k))).eval (2*k)
def expHalf (u : Code) : Code := ⟨2^64, fun H =>
  let k := steps H
  shrink (2^(2*k-H)) (iterate (2^(2*k)) (initial u k) k)⟩

theorem expHalfGood (h : Good u z) (hz : ‖z‖ ≤ 32) (hr : 0 ≤ z.re) :
    Good (expHalf u) (Complex.exp z) := by
  constructor
  · change ‖Complex.exp z‖ ≤ ((2^64:ℕ):ℝ)
    push_cast
    rw [Complex.norm_exp]
    refine le_trans (Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz)) ?_
    rw [show (32:ℝ) = (32:ℕ) * (1:ℝ) by norm_num,Real.exp_nat_mul]
    exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 32) (by norm_num)
  intro H
  let k := steps H
  let a := initial u k
  let x := fun i => unpack (2*k) (iterate (2^(2*k)) a i)
  have hs : ‖x 0-(1+seedArg z k)‖ ≤ 3*stepSize (2*k) := by
    have hu : Good (add (num 1) (divide u (2^k))) (1+seedArg z k) := by
      simpa only [seedArg,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using
        (goodNum 1).plus (h.divideNat (show 0 < 2^k by positivity))
    exact (hu.accurate (2*k)).trans (by linarith [small (2*k)])
  have hu (i : ℕ) : ‖x (i+1)-x i*x i‖ ≤ stepSize (2*k) := by
    have he (D : ℤ) (v : VecZ) : iterate D v (i+1) =
        shrink D (times (iterate D v i) (iterate D v i)) := by simp only [iterate,Nat.fold_succ]
    simp only [x,he]
    rw [shrinkEq (2*k) (2*k),timesEq]
    exact encodeBound _ _
  have hx := Seeds.exponential (H:=H) x hz hr hs hu
  have he : (expHalf u).eval H = encode H (x k) := by
    change shrink (2^(2*k-H)) (iterate (2^(2*k)) a k) = encode H (unpack (2*k) _)
    rw [shrinkEq H (2*k-H),show H+(2*k-H) = 2*k by unfold k steps; omega]
  rw [he]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (x k) _).trans
    ((add_le_add (quantTight H _) hx).trans_eq (by ring))

def repeatSquare (u : Code) : ℕ → Code
  | 0 => u
  | n+1 => let v := repeatSquare u n; mul v v

theorem repeatGood (h : Good u z) (n : ℕ) :
    Good (repeatSquare u n) (z^(2^n)) := by
  induction n with
  | zero => simpa [repeatSquare] using h
  | succ n ih =>
    rw [pow_succ 2 n,pow_mul,pow_two]
    exact ih.product ih

def scaleDepth (u : Code) :=
  let v := u.eval 0
  Nat.clog 2 (v.1.natAbs + v.2.natAbs + 1)

theorem scaleBound (h : Good u z) : ‖z‖ ≤ (2:ℝ)^scaleDepth u := by
  let v := u.eval 0
  have ht := h.accurate 0
  have eq : unpack 0 v = Series.asC v := by simp [unpack,Series.asC]
  change ‖unpack 0 v-z‖ ≤ _ at ht
  rw [eq,norm_sub_rev,stepSize,pow_zero,inv_one] at ht
  have hh := (show ‖z‖ ≤ ‖z - Series.asC v‖ + ‖Series.asC v‖ by simpa using norm_add_le (z-Series.asC v) (Series.asC v)).trans
    (add_le_add ht (Series.vectorGood v).bounded)
  have he := Nat.le_pow_clog (by decide : 1 < 2) (v.1.natAbs+v.2.natAbs+1)
  apply hh.trans
  rw [add_comm]
  change ((v.1.natAbs+v.2.natAbs:ℕ):ℝ) + 1 ≤ (2:ℝ)^Nat.clog 2 (v.1.natAbs+v.2.natAbs+1)
  exact_mod_cast he

def expCode (u : Code) :=
  let k := scaleDepth u
  let v := add (divide u (2^k)) (num 1)
  repeatSquare (mul (expHalf v) (inv 1 (expHalf (num 1)))) k

theorem expGood (h : Good u z) : Good (expCode u) (Complex.exp z) := by
  let k := scaleDepth u
  let t := z / 2^k
  have ht : ‖t‖ ≤ 1 := by
    rw [show t = seedArg z k from rfl,Seeds.seedNorm,div_le_one (by positivity)]
    exact scaleBound h
  have hv : Good (divide u (2^k)) t := by
    simpa only [t,Nat.cast_pow,Nat.cast_ofNat] using h.divideNat (show 0 < 2^k by positivity)
  have ho : Good (num 1) 1 := by simpa using goodNum 1
  have hp := expHalfGood (hv.plus ho) ((norm_add_le _ _).trans (by rw [norm_one]; linarith))
    (by rw [Complex.add_re,Complex.one_re]; linarith [(abs_le.mp ((Complex.abs_re_le_norm t).trans ht)).1])
  have he := expHalfGood ho (by norm_num) (by norm_num)
  have hi := he.inverse (Complex.exp_ne_zero _) (Q:=1)
    (by rw [norm_inv,Complex.norm_exp,Complex.one_re,Nat.cast_one]; exact inv_le_one_of_one_le₀ (Real.one_le_exp_iff.mpr (by norm_num)))
  have hh := repeatGood (hp.product hi) k
  rw [Complex.exp_add,mul_inv_cancel_right₀ (Complex.exp_ne_zero _),← Complex.exp_nat_mul] at hh
  have heq : ((2^k:ℕ):ℂ)*t = z := by
    unfold t
    push_cast
    exact mul_div_cancel₀ _ (by norm_num)
  rw [heq] at hh
  exact hh

