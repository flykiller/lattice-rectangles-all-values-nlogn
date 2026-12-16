import LatticeCross
import LatticeVec
import LineLevels
noncomputable section
namespace Rectangles.Analysis.Line
open scoped Classical
def errY (C t : ℝ) (u : VecZ) := C*(t*u.1-u.2)
def sizeZ (C t : ℝ) (u : VecZ) := max |(u.1:ℝ)| |errY C t u|
def shear (u v : VecZ) (k : ℤ) : VecZ := (v.1-k*u.1,v.2-k*u.2)
def pivotZ (C t : ℝ) (u v : VecZ) :=
  if |errY C t u| ≤ |(u.1:ℝ)| then round ((v.1:ℝ)/u.1)
  else round (errY C t v/errY C t u)
def shrink (C t : ℝ) (u v : VecZ) := shear u v (pivotZ C t u v)
def reduceZ (C t : ℝ) : ℕ → VecZ → VecZ → VecZ × VecZ
  | 0,u,v => (u,v)
  | n+1,u,v =>
    let w := shrink C t u v
    if 3*sizeZ C t u ≤ 4*sizeZ C t w then (u,w)
    else reduceZ C t n w (-u.1,-u.2)

variable {u v : VecZ} {C t : ℝ}

theorem sizeMin (hc : 1 ≤ C) (h : crossZ u v = 1) : 1 ≤ sizeZ C t u := by
  by_cases hx : u.1 = 0
  · have hy : u.2 ≠ 0 := by intro he; simp [crossZ,hx,he] at h
    have hh : (1:ℝ) ≤ |(u.2:ℝ)| := by
      exact_mod_cast (show (1:ℤ) ≤ |u.2| by have := abs_pos.mpr hy; omega)
    apply le_max_of_le_right
    simp only [errY,hx,Int.cast_zero,mul_zero,zero_sub,abs_mul,abs_neg,abs_of_pos (by linarith : 0 < C)]
    exact one_le_mul_of_one_le_of_one_le hc hh
  · apply le_max_of_le_left
    exact_mod_cast (show (1:ℤ) ≤ |u.1| by have := abs_pos.mpr hx; omega)

theorem reduceAxis {x y z w : ℝ} (hx : 0 < |x|) (hy : |y| ≤ |x|)
    (hz : |z| ≤ |x|/2) (hd : |x*w-y*z| = C)
    (hs : 3*|x| ≤ 4*max |z| |w|) : |x| *max |z| |w| ≤ 3*C := by
  have he : |z| ≤ |w| := by
    by_contra! h
    rw [max_eq_left h.le] at hs
    linarith
  rw [max_eq_right he] at hs ⊢
  have hb : |x| *|w| ≤ C + |y| *|z| := by
    rw [← abs_mul,← abs_mul,← hd]
    simpa using abs_add_le (x*w-y*z) (y*z)
  linarith only [hb,mul_le_mul_of_nonneg_right hy (abs_nonneg z),
    mul_le_mul_of_nonneg_left hz hx.le,mul_le_mul_of_nonneg_left hs hx.le]

theorem roundAxis {x : ℝ} (hx : x ≠ 0) (z : ℝ) :
    |z-round (z/x)*x| ≤ |x|/2 := by
  rw [show z-round (z/x)*x = (z/x-round (z/x))*x by field_simp,abs_mul]
  linarith only [mul_le_mul_of_nonneg_right (abs_sub_round (z/x)) (abs_nonneg x)]

theorem shearDet (h : crossZ u v = 1) (k : ℤ) : crossZ u (shear u v k) = 1 := by
  unfold crossZ shear at *
  dsimp only
  linear_combination h

theorem reducedBound (hc : 1 ≤ C) (h : crossZ u v = 1)
    (hs : 3*sizeZ C t u ≤ 4*sizeZ C t (shrink C t u v)) :
    sizeZ C t u * sizeZ C t (shrink C t u v) ≤ 3*C := by
  let w := shrink C t u v
  have he : crossZ u w = 1 := shearDet h _
  have hd : |(u.1:ℝ)*errY C t w - errY C t u*w.1| = C := by
    have hi : (u.1:ℝ)*w.2-u.2*w.1 = 1 := by exact_mod_cast (show u.1*w.2-u.2*w.1 = 1 from he)
    rw [show (u.1:ℝ)*errY C t w - errY C t u*w.1 = -C by
      unfold errY; linear_combination -C*hi,abs_neg,abs_of_pos (by linarith : 0 < C)]
  have hp := sizeMin (t:=t) hc h
  change 3*sizeZ C t u ≤ 4*sizeZ C t w at hs
  change sizeZ C t u * sizeZ C t w ≤ _
  unfold sizeZ at hs hp ⊢
  by_cases ha : |errY C t u| ≤ |(u.1:ℝ)|
  · rw [max_eq_left ha] at hs hp ⊢
    refine reduceAxis (by linarith) ha ?_ hd hs
    simp only [w,shrink,pivotZ,ite_eq_left ha,shear,Int.cast_sub,Int.cast_mul]
    exact roundAxis (abs_pos.mp (by linarith)) _
  · rw [max_eq_right (le_of_not_ge ha),max_comm |(w.1:ℝ)|] at hs ⊢
    rw [max_eq_right (le_of_not_ge ha)] at hp
    rw [abs_sub_comm] at hd
    refine reduceAxis (by linarith) (le_of_not_ge ha) ?_ hd hs
    have hw : errY C t w = errY C t v - round (errY C t v/errY C t u)*errY C t u := by
      simp only [w,shrink,pivotZ,ite_eq_right ha]
      simp only [shear,errY,Int.cast_sub,Int.cast_mul]
      ring
    rw [hw]
    exact roundAxis (abs_pos.mp (by linarith)) _

theorem fuelBound (hc : 1 ≤ C) (n : ℕ) (h : crossZ u v = 1)
    (hf : sizeZ C t u < (4/3:ℝ)^n) :
    let b := reduceZ C t n u v
    crossZ b.1 b.2 = 1 ∧ sizeZ C t b.1 * sizeZ C t b.2 ≤ 3*C := by
  induction n generalizing u v with
  | zero => rw [pow_zero] at hf; exact False.elim ((not_lt.mpr (sizeMin hc h)) hf)
  | succ n ih =>
    rw [reduceZ]
    dsimp only
    split
    · rename_i hs
      exact ⟨shearDet h _,reducedBound hc h hs⟩
    · rename_i hs
      apply ih
      · have he : crossZ u (shrink C t u v) = 1 := shearDet h _
        unfold crossZ at *
        dsimp only
        linear_combination he
      · rw [pow_succ] at hf
        linarith

def factorZ (m : ℕ) : ℝ := 4*(m:ℝ)^2
def basisZ (N m : ℕ) (t : ℝ) :=
  reduceZ (factorZ m) t (3*(precision N+5)) (0,-1) (1,0)

theorem factorPos {m : ℕ} (hm : 0 < m) : 1 ≤ factorZ m := by
  have hh : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold factorZ
  nlinarith

theorem basisBound {N m : ℕ} (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (t : ℝ) :
    let b := basisZ N m t
    crossZ b.1 b.2 = 1 ∧ sizeZ (factorZ m) t b.1 * sizeZ (factorZ m) t b.2 ≤ 3*factorZ m := by
  have hc := factorPos hm
  apply fuelBound hc _ (by norm_num [crossZ] : crossZ (0,-1) (1,0) = 1)
  have he : sizeZ (factorZ m) t (0,-1) = factorZ m := by
    simp [sizeZ,errY,abs_of_pos (by linarith : 0 < factorZ m),max_eq_right (by linarith : 0 ≤ factorZ m)]
  rw [he,pow_mul]
  have hp : (N:ℝ)+2 ≤ (2:ℝ)^precision N := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (N+2)
  have hs : (m:ℝ)^2 ≤ 4*N := by
    exact_mod_cast (show m^2 ≤ 4*N by
      have hh := Nat.pow_le_pow_left hk 2
      have := Nat.sqrt_le N
      nlinarith)
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (2:ℝ) ≤ (4/3:ℝ)^3) (precision N+5))
  rw [pow_add]
  unfold factorZ
  linarith
end Rectangles.Analysis.Line
