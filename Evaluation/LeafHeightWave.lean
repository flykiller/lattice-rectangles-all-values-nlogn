import LeafHeightDen
namespace Rectangles.LeafHeight
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {M : Submonoid ℂ} {S T : Set ℂ} {x y z : ℂ} {n k c d : ℕ}

open Rectangles.Analysis Rectangles.Analysis.Digits.Fast
open Line Line.Fixed Safe Far _root_.Rectangles.Analysis.Tree
open Nodal (orders)
open LeafBank (meshEq meshPos)
open scoped ComplexConjugate
variable {ι : Type} {v : ι → ℂ} {N i : ℕ} {u : LeafKey}

theorem imagBounds (hn : 2^32 ≤ N) (hu : u ∈ leafKeys N) :
    u.1.2 ∈ axisZ 16385 ∧ u.2.2 ∈ axisZ 16385 := by
  have hs : 1 < N.sqrt := by by_contra! h; have := (Nat.sqrt_lt.mp (show N.sqrt < 2 by omega)); omega
  have hl : leafM N ≤ N.sqrt := by
    refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2*Nat.clog 2 N.sqrt/5 ≤ Nat.clog 2 N.sqrt-1 by omega)) ?_
    exact (Nat.pow_pred_clog_lt_self 2 hs).le
  have h := Nodal.leafKeyFits hn hl 0
  simp only [leafKeys,mem_product,mem_singleton] at hu h
  refine ⟨hu.1.2,?_⟩
  rw [hu.2.2]
  have he : (leafDigit N (Line.leafB N 0)).2 =
      (Nodal.leafKey N 0 (leafM N)).1.2 := by
    simp only [Nodal.leafKey,Nodal.leafA,Nodal.angle,Line.leafB,leafDigit,phaseRate,Nodal.phaseRate,
      Complex.mul_im,Complex.sub_im,Complex.intCast_im,Complex.natCast_im,Complex.natCast_re,
      sub_zero,mul_zero,zero_add]
  rw [he]
  exact h.1.2

def drift (b : ℤ) := -(2:ℂ)*Real.pi*b
def spin (a : Fin orders) := (4:ℂ)*Real.pi*Nodal.fixed a*Complex.I
def waveAt (N : ℕ) (u : LeafKey) (i : ℕ) (a : Fin orders) :=
  Far.wave (Line.residual N u i) (leafG N) (Real.pi*(basePoint N u i).im) (Nodal.fixed a)
def turn (N : ℕ) (u : LeafKey) (i : ℕ) :=
  Complex.exp ((Line.residual N u i:ℂ)*2*Real.pi*Complex.I)

theorem turnPow (N : ℕ) (u : LeafKey) (i : ℕ) :
    turn N u i ^ (LeafBank.mesh N*leafM N) = 1 := by
  let d := LeafBank.mesh N*leafM N
  let j := Short.numAt N u i - centerLift N u i * (d:ℤ)
  have he : Short.den N = (d:ℤ) := by simp [Short.den,d,LeafBank.mesh,show Short.width N = leafM N from rfl]
  have hd : 0 < d := Nat.mul_pos (meshPos N) (balanced N).pos
  have hr : (d:ℝ)*Line.residual N u i = j := by
    rw [Line.residual,Short.pointEq,he]
    simp only [j,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    field_simp
  change turn N u i ^ d = _
  rw [turn,← Complex.exp_nat_mul,← mul_assoc,← mul_assoc,← mul_assoc,
    ← Complex.ofReal_natCast,← Complex.ofReal_mul,hr,Complex.ofReal_intCast]
  simpa only [mul_assoc] using Complex.exp_int_mul_two_pi_mul_I j

theorem waveEq (N : ℕ) (u : LeafKey) (i : ℕ) (a : Fin orders) :
    waveAt N u i a = turn N u i *
      Complex.exp (drift u.1.2 / LeafBank.mesh N) *
      Complex.exp (drift u.2.2 * i / ((LeafBank.mesh N:ℂ)*leafM N)) *
      Complex.exp (spin a / LeafBank.mesh N) := by
  have hy : (basePoint N u i).im =
      u.1.2 * (1/(LeafBank.mesh N:ℝ)) + u.2.2 * (1/(LeafBank.mesh N:ℝ)) * ((i:ℝ)/leafM N) := by
    simp only [basePoint,leafUnpack,Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      mul_zero,zero_add,rel,meshEq]
  have hg : leafG N = 2/(LeafBank.mesh N:ℝ) := by
    have hh := meshEq N
    unfold leafD at hh
    rw [show (2:ℝ)/LeafBank.mesh N = 2*(1/LeafBank.mesh N) by ring]
    linarith
  rw [waveAt,Far.wave,Window.phase,← Complex.exp_nat_mul,turn,
    ← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  congr 1
  rw [Far.arg,hg,hy,drift,drift,spin]
  push_cast
  have hm := meshPos N
  have hl : 0 < leafM N := (balanced N).pos
  rw [add_mul _ _ Complex.I,mul_assoc _ Complex.I Complex.I,Complex.I_mul_I]
  field_simp
  ring

