import Partners
noncomputable section
namespace Rectangles.Analysis.Poles
open Finset
open scoped Classical

def coeff (w : Bool) (k : ℕ) : ℂ := if w then k else 1
def joint (w : Bool) (n : ℕ) : ℂ :=
  if w then ((n:ℂ)^2-n)/2 else (n:ℂ)-1
def first (w : Bool) (n : ℕ) (r u : ℂ) :=
  wave r n * ((if u = r then joint w n else 0) +
    if w then n*geom (r/u) - moment (r/u) else geom (r/u))
def second (w : Bool) (n : ℕ) (u r : ℂ) :=
  wave u n * (if w then moment (u/r) else geom (u/r))

def mode (w : Bool) (n : ℕ) (r u : ℂ) :=
  ∑ k ∈ Icc 1 (n-1), coeff w k * wave r k * wave u (n-k)

theorem modeStep (w : Bool) {n : ℕ} (hn : 0 < n) (r u : ℂ) :
    mode w (n+1) r u = (mode w n r u + coeff w n * wave r n) * u⁻¹ := by
  have he : n+1-1 = n-1+1 := by omega
  rw [mode,he,sum_Icc_succ_top (by omega),show n-1+1=n by omega,
    Nat.add_sub_cancel_left,show wave u 1 = u⁻¹ by simp [wave],add_mul,mode,sum_mul]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [mem_Icc] at hk
  simp only [show n+1-k=n-k+1 by omega,wave,pow_succ _ (n-k),mul_assoc]

theorem geomDiv {r u : ℂ} (hu : u ≠ 0) (h : u ≠ r) : geom (r/u) = r/(u-r) := by
  have he : 1-r/u = (u-r)/u := by rw [sub_div,div_self hu]
  rw [geom,he]
  have hx := sub_ne_zero.mpr h
  field_simp

theorem momentDiv {r u : ℂ} (hu : u ≠ 0) (h : u ≠ r) :
    moment (r/u) = r*u/(u-r)^2 := by
  have he : 1-r/u = (u-r)/u := by rw [sub_div,div_self hu]
  rw [moment,he]
  have hx := sub_ne_zero.mpr h
  field_simp

theorem modeBase (w : Bool) {r u : ℂ} (hr : r ≠ 0) (hu : u ≠ 0) :
    first w 1 r u + second w 1 u r = 0 := by
  by_cases e : u = r
  · subst u; cases w <;> simp [first,second,joint,div_self hr,geom,moment]
  have hx := sub_ne_zero.mpr e
  have hy := sub_ne_zero.mpr (Ne.symm e)
  cases w <;> simp only [first,second,wave,ite_eq_right e,geomDiv hu e,geomDiv hr (Ne.symm e),
    momentDiv hu e,momentDiv hr (Ne.symm e),Bool.false_eq_true,ite_false,ite_true,Nat.cast_one,pow_one] <;>
    field_simp
  all_goals ring

theorem modeUpdate (w : Bool) (n : ℕ) {r u : ℂ} (hr : r ≠ 0) (hu : u ≠ 0) :
    (first w n r u + second w n u r + coeff w n * wave r n) * u⁻¹ =
      first w (n+1) r u + second w (n+1) u r := by
  by_cases e : u = r
  · subst u
    cases w <;> simp [first,second,joint,coeff,div_self hr,geom,moment,wave,pow_succ] <;> ring
  have hs : second w (n+1) u r = second w n u r * u⁻¹ := by
    simp only [second,wave,pow_succ _ n]
    ring
  rw [hs,add_right_comm,add_mul]
  congr 1
  have hx := sub_ne_zero.mpr e
  have hid : wave r (n+1) = wave r n * r⁻¹ := pow_succ _ _
  cases w <;> simp only [first,coeff,hid,ite_eq_right e,geomDiv hu e,momentDiv hu e,
    Bool.false_eq_true,ite_false,ite_true,Nat.cast_add,Nat.cast_one,zero_add]
  all_goals
    generalize wave r n = R
    field_simp
  all_goals ring

theorem modeSplit (w : Bool) {n : ℕ} (hn : 0 < n) {r u : ℂ} (hr : r ≠ 0) (hu : u ≠ 0) :
    mode w n r u = first w n r u + second w n u r := by
  induction n, hn using Nat.le_induction with
  | base => rw [modeBase w hr hu]; simp [mode]
  | succ n hn ih => rw [modeStep w hn,ih,modeUpdate w n hr hu]

#print axioms modeSplit
end Rectangles.Analysis.Poles
