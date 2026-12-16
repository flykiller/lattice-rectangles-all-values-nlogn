import FastSampleCore
import FastRegNode
namespace Rectangles.Analysis.Digits.Fast.RegData
open Line Line.Fixed Safe Far Level Finset
open Nodal (orders)
open Interp (Ball)
open Line.ZTransform
set_option maxHeartbeats 950000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}

def vector (N : ℕ) (w : Bool) : Fin orders → VecZ :=
  fun i => sample (Nodal.stepsFor (Catalogue.bitsQ Catalogue.columns)+1) N w i.val

attribute [local irreducible] Catalogue.bitsQ Catalogue.columns matrixBits
theorem sampleError (N : ℕ) (w : Bool) (i : Fin orders) :
    ‖unpack (Regular.sampleBits N) (vector N w i) - remPart w (node N i)‖ ≤
      stepSize (Regular.sampleBits N) := by
  simp only [vector,sample,Catalogue.orderEq,Catalogue.sampleWidthEq]
  exact LeafBank.probeBound (remainderGood N w i) _ (by omega)

theorem depends {M : ℕ} (h : growthR N = growthR M) (w : Bool) :
    vector N w = vector M w := by
  have he : Short.radius N = Short.radius M := by
    have hu : (Short.radius N:ℝ) = Short.radius M := (Line.radEq N).trans (h.trans (Line.radEq M).symm)
    exact_mod_cast hu
  funext i
  simp only [vector,sample,Catalogue.sampleWidth,remainder,point,denom,he]

noncomputable section
open scoped Classical

-- Extend the sample function to the real radii used in the analytic interpolation lemma.
-- Executable code only uses vector and never takes this branch on a real input.
def values (w : Bool) (R : ℝ) : Fixed.Samples :=
  if h : ∃ M, growthR M = R then
    fun i => unpack (Nodal.needBits R orders) (vector h.choose w i)
  else Nodal.regularValues w R

theorem samplesEq (N : ℕ) (w : Bool) :
    (fun i => unpack (Regular.sampleBits N) (vector N w i)) = values w (growthR N) := by
  have h : ∃ M, growthR M = growthR N := ⟨N,rfl⟩
  rw [values,dite_eq_left h,depends h.choose_spec]
  rfl

theorem atRadius (R : ℝ) (w : Bool) (i : Fin orders) :
    ‖values w R i - (remPart w ∘ Nodal.nodes 8 R 0) i‖ ≤ stepSize (Nodal.needBits R orders) := by
  by_cases h : ∃ M, growthR M = R
  · obtain ⟨M,rfl⟩ := h
    rw [← samplesEq]
    exact sampleError M w i
  rw [values,dite_eq_right h]
  exact quantBound _ _

open Metric Polynomial
open Nodal (diskError needBits gridError rate)
def interpolant (w : Bool) (R : ℝ) :=
  Lagrange.interpolate univ (Nodal.nodes 8 R 0) (values w R)
variable {x : ℂ}
theorem regularError {R : ℝ} (hr : 1 ≤ R) (w : Bool) (hx : ‖x‖ ≤ 1/(16*R)) :
    ‖(interpolant w R).eval x - remPart w x‖ ≤ 192*(1/(2*R))^orders := by
  have hp : 0 < R := by linarith
  let r := 1/(16*R)
  have he : mesh 8 R = r := by unfold mesh r; field_simp; ring
  have h1 : 0 < r := by unfold r; positivity
  have h2 : r ≤ 1/16 := div_le_div₀ (by norm_num) le_rfl (by norm_num) (by linarith)
  have hi : Function.Injective (Nodal.nodes 8 R 0) := by
    intro i j h
    exact Nodal.distinct (mul_left_cancel₀ (by rw [he]; exact_mod_cast h1.ne' : (mesh 8 R:ℂ) ≠ 0)
      (add_left_cancel h))
  have hv (i) : dist (Nodal.nodes 8 R 0 i) 0 ≤ r := by
    unfold Nodal.nodes
    rw [zero_add,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,he,abs_of_pos h1]
    exact mul_le_of_le_one_right h1.le (Nodal.inside _)
  have hd : 0 < 1/2-r := by linarith
  have ht : 2*r/(1/2-r) ≤ 1/(2*R) := by
    rw [div_le_div_iff₀ hd (by positivity)]
    have hh : r*(16*R) = 1 := div_mul_cancel₀ _ (by positivity)
    linarith
  have hg (i) : ‖values w R i - (remPart w ∘ Nodal.nodes 8 R 0) i‖ ≤ stepSize (needBits R orders) :=
    atRadius R w i
  have hm : 0 < mesh 8 R := he.symm ▸ h1
  have hd' : dist x 0 ≤ mesh 8 R := by rw [he,dist_zero_right]; exact hx
  have herr := (diskError hm hd' _ _ hg).trans
    ((mul_comm _ _).le.trans (gridError hr))
  have hs : rate R + 144*(1/(2*R))^orders ≤ 192*(1/(2*R))^orders := by
    unfold rate
    linarith only [show 0 ≤ (1/(2*R))^orders by positivity]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add herr ?_).trans hs)
  refine (Far.contour _ (remDiff w) (by norm_num) (remBound w) hi h1.le (by linarith)
    (by simpa [r] using hx : dist x 0 ≤ r) hv).trans ?_
  have hi' : (1/2-r)⁻¹ ≤ 3 := (inv_le_iff_one_le_mul₀ hd).mpr (by linarith)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_left₀ (by positivity) ht orders)
    (mul_le_mul_of_nonneg_right hi' (by norm_num : (0:ℝ) ≤ 96)) (by positivity)
      (by positivity)) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  ring


