import FastSampleCore
import FastLeafVerify
namespace Rectangles.Analysis.Digits.Fast.RegData
open Line Line.Fixed Safe Far Level Finset
open Nodal (orders)
open Interp (Ball)
open Line.ZTransform
set_option maxHeartbeats 950000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}

noncomputable def node (N : ℕ) (i : Fin orders) := Nodal.nodes 8 (growthR N) 0 i

theorem denomPos (N : ℕ) : 0 < denom N := by unfold denom Short.radius; positivity

theorem pointGood (N : ℕ) (i : Fin orders) : Good (point orders N i.val) (node N i) := by
  have he : (Short.radius N:ℝ) = growthR N := Line.radEq N
  have hh : (Line.mesh 8 (growthR N):ℂ) = (denom N:ℂ)⁻¹ := by
    rw [← he,Line.mesh,denom]
    push_cast
    rw [div_eq_mul_inv,mul_inv,mul_inv]
    ring
  rw [node,Nodal.nodes,zero_add,hh,mul_comm,← div_eq_mul_inv]
  exact (goodPhase Fixed.sizePos i.val).divideNat (denomPos N)

theorem nodeNorm (N : ℕ) (i : Fin orders) :
    ‖node N i‖ = 1/(16*growthR N) := by
  have hr : 1 ≤ growthR N := one_le_pow₀ (by norm_num)
  rw [node,Nodal.nodes,zero_add,norm_mul,Nodal.onCircle,mul_one,Complex.norm_real,
    Real.norm_eq_abs,Line.mesh,abs_of_pos (by positivity)]
  field_simp
  ring

theorem remainderGood (N : ℕ) (w : Bool) (i : Fin orders) :
    Good (remainder orders N w i.val) (remPart w (node N i)) := by
  let t := node N i
  have hr : 1 ≤ growthR N := one_le_pow₀ (by norm_num)
  have he : (denom N:ℝ) = 16*growthR N := by
    unfold denom
    rw [Nat.cast_mul,Nat.cast_ofNat,show (Short.radius N:ℝ) = growthR N from Line.radEq N]
  have ht : ‖t‖ = 1/(16*growthR N) := nodeNorm N i
  have hp : 0 < ‖t‖ := ht.symm ▸ (by positivity : 0 < 1/(16*growthR N))
  have hn := norm_pos_iff.mp hp
  have hi := (pointGood N i).inverse hn (Q:=denom N)
    (by change ‖t⁻¹‖ ≤ _; rw [norm_inv,ht,he,one_div,inv_inv])
  have hs : ‖t‖ ≤ 1/2 := by rw [ht]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hb : ‖t‖*(1/2) ≤ ‖1-Complex.exp t‖ := by
    rw [norm_sub_rev,← Eeq,norm_mul]
    exact mul_le_mul_of_nonneg_left (sepE hs) hp.le
  have hx : Complex.exp t ≠ 1 := by
    intro h
    rw [h,sub_self,norm_zero] at hb
    linarith
  have hq : ‖(1-Complex.exp t)⁻¹‖ ≤ ((2*denom N:ℕ):ℝ) := by
    rw [norm_inv,← one_div]
    refine (one_div_le_one_div_of_le (by positivity) hb).trans_eq ?_
    rw [ht,Nat.cast_mul,Nat.cast_ofNat,he]
    field_simp
  have hv := (LeafBank.expGood (pointGood N i)).kernel hx hq
  have h := Line.restore w hn
  rw [Regular.atZero] at h
  change Good _ (remPart w t)
  cases w
  · simp only [Line.kernel,Bool.false_eq_true,ite_false,Regular.geomDeriv,zero_mul,zero_add,
      neg_one_mul] at h
    rw [show remPart false t = geom (Complex.exp t) + t⁻¹ by rw [h]; ring]
    exact hv.1.plus hi
  · simp only [Line.kernel,ite_true,Regular.oddDeriv,one_mul,zero_mul,add_zero] at h
    rw [show remPart true t = moment (Complex.exp t) - t⁻¹*t⁻¹ by rw [h,← sq,← inv_pow]; ring]
    exact hv.2.minus (hi.product hi)

