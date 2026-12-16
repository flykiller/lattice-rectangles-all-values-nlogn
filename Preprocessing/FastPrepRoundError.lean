import FastPrepExactPlaces

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 320000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


variable {d : α → ℕ} {u' v' : α → Digits.Code} {z : α → ℂ}
open Line.ZTransform


namespace Algebraic
open Nodal (orders)
variable {l : ℕ} {u v : Digits.Code} {x' y' : ℝ} {a' : α → PairZ}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ

namespace Rounding
variable {s : ℤ} {M' : ℕ}

def span (m : ℕ) := 2*(m+2)+1
def slack (m : ℕ) := span m + 2
def width (u v : Digits.Code) (m : ℕ) := span m*v.bound+2*u.bound
def bits (l m : ℕ) (u v : Digits.Code) :=
  guardBits l (width u v m) + Nat.clog 2 (slack m)

def rounded (l m : ℕ) (u v : Digits.Code) : ℤ :=
  let b := bits l m u v
  let a := (u.eval b).1
  let z := (v.eval b).1
  (2*a+z+(slack m:ℤ))/(2*z)

theorem error (hu : CyclicRow.Exact l u x') (hv : CyclicRow.Exact l v y')
    (hs : |s| ≤ (span m:ℤ)) (b : ℕ) :
    |(s:ℝ)*(v.eval b).1-2*(u.eval b).1-((s:ℝ)*y'-2*x')*2^b| ≤ (slack m:ℝ) := by
  have hc : |(s:ℝ)| ≤ (span m:ℝ) := by exact_mod_cast hs
  have ht := mul_le_mul hc (CyclicRow.scaled hv b) (abs_nonneg _) (by positivity)
  have he := mul_le_mul_of_nonneg_left (CyclicRow.scaled hu b) (by norm_num : (0:ℝ) ≤ 2)
  rw [show (s:ℝ)*(v.eval b).1-2*(u.eval b).1-((s:ℝ)*y'-2*x')*2^b =
    (s:ℝ)*((v.eval b).1-y'*2^b)-2*((u.eval b).1-x'*2^b) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),slack]
  push_cast
  linarith only [ht,he]

theorem gap (hn : 0 < l) (hu : CyclicRow.Exact l u x') (hv : CyclicRow.Exact l v y')
    (hs : |s| ≤ (span m:ℤ)) (h : 2*x' < (s:ℝ)*y') :
    4*(slack m:ℝ) ≤ ((s:ℝ)*y'-2*x')*2^(bits l m u v) := by
  have hx : CyclicRow.Exact l (Digits.sub (Digits.mul (intCode s) v)
      (Digits.mul (Digits.num 2) u)) ((s:ℝ)*y'-2*x') := by
    simpa only [Nat.cast_ofNat] using
      (((CyclicRow.integral l s).times hv).minus ((CyclicRow.natural l 2).times hu))
  have hs' : (intCode s).bound ≤ span m := by
    change s.toNat+(-s).toNat ≤ span m
    have := abs_le.mp hs
    omega
  have he := clear hn hx (sub_pos.mpr h)
    (show _ ≤ width u v m from Nat.add_le_add (Nat.mul_le_mul_right _ hs') le_rfl)
  have hp : (slack m:ℝ) ≤ 2^Nat.clog 2 (slack m) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (slack m)
  rw [bits,pow_add,← mul_assoc]
  exact mul_le_mul he hp (by positivity) (by linarith only [he])
end Rounding
end Algebraic
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
