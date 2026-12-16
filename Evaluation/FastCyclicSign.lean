import FastCyclicReal
import FastCyclicNorm
namespace Rectangles.Analysis.Digits.Fast.CyclicRow
open Line Line.Fixed Safe Far Finset 
open Nodal (orders)
open scoped ComplexConjugate IntermediateField
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
variable {N n i j k d b m a : ℕ}

variable {u v : Code} {x y : ℝ}

theorem scaled (h : Exact n u x) (b : ℕ) :
    |((u.eval b).1:ℝ) - x*2^b| ≤ 1 := by
  have he := (Complex.abs_re_le_norm _).trans ((Cert.good h).accurate b)
  simp only [Complex.sub_re,unpack,Complex.ofReal_re,stepSize] at he
  rw [← div_le_div_iff_of_pos_right (show (0:ℝ) < 2^b by positivity),
    ← abs_of_pos (show (0:ℝ) < 2^b by positivity),← abs_div,
    abs_of_pos (show (0:ℝ) < 2^b by positivity),sub_div,mul_div_cancel_right₀ _ (by positivity),one_div]
  exact he

def nonneg (n : ℕ) (u : Code) :=
  let v := (u.eval 3).1
  if 1 < v then true else if v < -1 then false else decide (-1 ≤ (u.eval (depth n u+2)).1)

theorem nonnegEq (hn : 0 < n) (h : Exact n u x) :
    nonneg n u = true ↔ 0 ≤ x := by
  have he := abs_le.mp (scaled h 3)
  simp only [nonneg]
  split
  · rename_i h1
    have hh : (1:ℝ) < (u.eval 3).1 := by exact_mod_cast h1
    exact iff_of_true rfl (by linarith)
  split
  · rename_i h1
    have hh : ((u.eval 3).1:ℝ) < -1 := by exact_mod_cast h1
    exact iff_of_false (by decide) (by linarith)
  rw [decide_eq_true_eq]
  have hs := abs_le.mp (scaled h (depth n u+2))
  rw [pow_add] at hs
  constructor
  · intro hm
    have hm' : (-1:ℝ) ≤ (u.eval (depth n u+2)).1 := by exact_mod_cast hm
    by_contra! hx
    have hg := separated hn h (by exact_mod_cast hx.ne)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_neg hx] at hg
    linarith only [hs.2,hg,hm']
  · intro hx
    have hh : (-1:ℝ) ≤ (u.eval (depth n u+2)).1 := by
      linarith only [hs.1,show 0 ≤ x*2^depth n u by positivity]
    exact_mod_cast hh

def leCode (n : ℕ) (u v : Code) := nonneg n (sub v u)

theorem leEq (hn : 0 < n) (h : Exact n u x) (g : Exact n v y) :
    leCode n u v = true ↔ x ≤ y := by
  rw [leCode,nonnegEq hn (g.minus h),sub_nonneg]

