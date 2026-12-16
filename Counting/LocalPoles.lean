import PairMode
import LayerCoeff
noncomputable section
namespace Rectangles.Analysis.Poles
open Finset
open scoped Classical

def denom (w : Bool) (a j : ℕ) : ℂ :=
  if w then (a:ℂ)^2*j else (a:ℂ)*j

theorem levelModes (w : Bool) {a j : ℕ} (ha : 0 < a) (hj : 0 < j) (n : ℕ) :
    level w a j n = (∑ r ∈ roots a, ∑ u ∈ roots j, mode w n r u) / denom w a j := by
  have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hj' : (j:ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  have he (r : ℂ) : (∑ u ∈ roots j, mode w n r u) =
      ∑ k ∈ Icc 1 (n-1), coeff w k * wave r k *
        (if j ∣ n-k then (j:ℂ) else 0) := by
    unfold mode
    rw [sum_comm]
    simp_rw [← mul_sum,characterSum hj]
  simp_rw [he]
  rw [sum_comm,sum_div,level]
  apply sum_congr rfl
  intro k _
  rw [← sum_mul,← mul_sum,characterSum ha]
  by_cases h : a ∣ k <;> by_cases g : j ∣ n-k <;> cases w <;>
    simp [h,g,coeff,denom,ha',hj']
  field_simp

/-- The three columns of the principal part in Appendix D.1. -/
def p1 (w : Bool) (a j : ℕ) (r : ℂ) : ℂ :=
  if r^a = 1 then
    if r^j = 1 then
      if w then j/(12*(a:ℂ)^2)-1/(12*j) else -1/(2*(a:ℂ))-1/(2*j)
    else if w then -(j:ℂ)*moment (r^j)/(a:ℂ)^2 else geom (r^j)/a
  else if r^j = 1 then
    if w then moment (r^a)/j else geom (r^a)/j
  else 0

def p2 (w : Bool) (a j : ℕ) (r : ℂ) : ℂ :=
  if r^a = 1 then
    if r^j = 1 then
      if w then -1/(2*(a:ℂ)^2) else 1/((a:ℂ)*j)
    else if w then geom (r^j)/(a:ℂ)^2 else 0
  else 0

def p3 (w : Bool) (a j : ℕ) (r : ℂ) : ℂ :=
  if r^a = 1 ∧ r^j = 1 then
    if w then 1/((a:ℂ)^2*j) else 0
  else 0

def principal (w : Bool) (a j n : ℕ) (r : ℂ) :=
  p1 w a j r + n*p2 w a j r + (n:ℂ)^2/2*p3 w a j r

def atFirst (w : Bool) (a j n : ℕ) (r : ℂ) :=
  if r^a = 1 then ∑ u ∈ roots j, first w n r u else 0

def atSecond (w : Bool) (a j n : ℕ) (r : ℂ) :=
  if r^j = 1 then ∑ u ∈ roots a, second w n r u else 0

theorem firstRegular (w : Bool) {j : ℕ} (hj : 0 < j) (n : ℕ) {r : ℂ} (hr : r^j ≠ 1) :
    (∑ u ∈ roots j, first w n r u) =
      wave r n * (if w then (n:ℂ)*(j*geom (r^j)) - (j:ℂ)^2*moment (r^j)
        else j*geom (r^j)) := by
  have hn := mt (rootMem hj r).mp hr
  obtain ⟨h0,h1⟩ := regularPartner hj hr
  cases w <;> simp only [first,← mul_sum,sum_add_distrib,sum_ite_eq',ite_eq_right hn,zero_add,
    Bool.false_eq_true,ite_false,ite_true,sum_sub_distrib,h0,h1]

theorem firstCommon (w : Bool) {j : ℕ} (hj : 0 < j) (n : ℕ) {r : ℂ} (hr : r^j = 1) :
    (∑ u ∈ roots j, first w n r u) =
      wave r n * (joint w n + if w then (n:ℂ)*((1-(j:ℂ))/2) - (1-(j:ℂ)^2)/12
        else (1-(j:ℂ))/2) := by
  have hm := (rootMem hj r).mpr hr
  obtain ⟨h0,h1⟩ := singularPartner hj hr
  cases w <;> simp only [first,← mul_sum,sum_add_distrib,sum_ite_eq',ite_eq_left hm,
    Bool.false_eq_true,ite_false,ite_true,sum_sub_distrib,h0,h1]

theorem secondRegular (w : Bool) {a : ℕ} (ha : 0 < a) (n : ℕ) {r : ℂ} (hr : r^a ≠ 1) :
    (∑ u ∈ roots a, second w n r u) =
      wave r n * (if w then (a:ℂ)^2*moment (r^a) else a*geom (r^a)) := by
  obtain ⟨h0,h1⟩ := regularPartner ha hr
  cases w <;> simp only [second,← mul_sum,Bool.false_eq_true,ite_false,ite_true,h0,h1]

theorem secondCommon (w : Bool) {a : ℕ} (ha : 0 < a) (n : ℕ) {r : ℂ} (hr : r^a = 1) :
    (∑ u ∈ roots a, second w n r u) =
      wave r n * (if w then (1-(a:ℂ)^2)/12 else (1-(a:ℂ))/2) := by
  obtain ⟨h0,h1⟩ := singularPartner ha hr
  cases w <;> simp only [second,← mul_sum,Bool.false_eq_true,ite_false,ite_true,h0,h1]

theorem localTable (w : Bool) {a j : ℕ} (ha : 0 < a) (hj : 0 < j) (n : ℕ) (r : ℂ) :
    (atFirst w a j n r + atSecond w a j n r) / denom w a j =
      wave r n * principal w a j n r := by
  have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hj' : (j:ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  unfold atFirst atSecond
  by_cases h : r^a = 1 <;> by_cases g : r^j = 1
  · rw [ite_eq_left h,ite_eq_left g,firstCommon w hj n g,secondCommon w ha n h]
    cases w
    · simp [denom,principal,p1,p2,p3,h,g,joint]; field_simp; ring
    · simp only [denom,principal,p1,p2,p3,h,g,joint,and_self,ite_true]
      have e1 : (j:ℂ)/(12*(a:ℂ)^2) = ((j:ℂ)^2/12)/((a:ℂ)^2*j) := by
        field_simp
      have e2 : 1/(12*(j:ℂ)) = ((a:ℂ)^2/12)/((a:ℂ)^2*j) := by
        field_simp
      have e3 : -1/(2*(a:ℂ)^2) = (-(j:ℂ)/2)/((a:ℂ)^2*j) := by
        field_simp
      rw [e1,e2,e3]
      ring
  · rw [ite_eq_left h,ite_eq_right g,firstRegular w hj n g]
    cases w <;> simp [denom,principal,p1,p2,p3,h,g] <;> field_simp
    ring
  · rw [ite_eq_right h,ite_eq_left g,secondRegular w ha n h]
    cases w <;> simp [denom,principal,p1,p2,p3,h,g] <;> field_simp
  · simp [h,g,principal,p1,p2,p3]

#print axioms localTable
end Rectangles.Analysis.Poles
