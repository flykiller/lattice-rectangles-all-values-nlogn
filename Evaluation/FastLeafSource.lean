import FastLeafConstruct
import FastLeafExp
namespace Rectangles.Analysis.Digits.Fast.LeafBank
open Line Line.Fixed Safe Far
open Line.ZTransform
open Nodal (orders)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}

def mesh (N : ℕ) := 16384 * Short.radius N ^ 3
def unscale (N : ℕ) (u : VecZ) := divide (Series.vector u) (mesh N)
def center (N : ℕ) (k : LeafKey) (i : ℕ) :=
  sub (add (unscale N k.1) (mul (unscale N k.2) (divide (num i) (Short.width N))))
    (CyclicRow.intCode (Short.liftAt N k i))
def position (n N : ℕ) (k : LeafKey) (i a : ℕ) :=
  mul (mul Series.piCode
    (add (center N k i) (mul (divide (num 2) (mesh N)) (Digits.phase n a)))) imag

def kernel (n N : ℕ) (w : Bool) (k : LeafKey) (i a : ℕ) :=
  let v := expCode (position n N k i a)
  let q := 1536 * Short.radius N ^ 2
  if w then momentAt q (mul v v) else geomAt q (mul v v)

theorem meshPos (N : ℕ) : 0 < mesh N := by unfold mesh Short.radius; positivity
theorem meshEq (N : ℕ) : leafD N = 1/(mesh N:ℝ) := by
  unfold leafD leafG leafH mesh
  have hr : (Short.radius N:ℝ) = growthR N := Line.radEq N
  have ht : 0 < growthR N := by unfold growthR; positivity
  push_cast
  rw [hr]
  field_simp
  ring

theorem unscaleGood (N : ℕ) (u : VecZ) : Good (unscale N u) (leafUnpack N u) := by
  have he : leafUnpack N u = Series.asC u / (mesh N:ℂ) := by
    apply Complex.ext <;> simp only [Complex.div_natCast_re,Complex.div_natCast_im,
      leafUnpack,Series.asC,meshEq] <;> ring
  rw [he]
  exact (Series.vectorGood _).divideNat (meshPos N)

theorem centerGood (N : ℕ) (k : LeafKey) (i : ℕ) :
    Good (center N k i) (basePoint N k i - (centerLift N k i:ℂ)) := by
  have hw : Short.width N = leafM N := rfl
  have hi : Good (divide (num i) (Short.width N)) (rel N i:ℂ) := by
    rw [rel,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast,hw]
    exact (goodNum i).divideNat (show 0 < leafM N from (balanced N).pos)
  rw [center,Short.liftEq]
  exact ((unscaleGood N k.1).plus ((unscaleGood N k.2).product hi)).minus
    (CyclicRow.certInt orders _).good

theorem positionGood (N : ℕ) (k : LeafKey) (i : ℕ) (a : Fin orders) :
    Good (position orders N k i a.val)
      (Far.arg (residual N k i) (leafG N) (Real.pi*(basePoint N k i).im) (Nodal.fixed a)*Complex.I) := by
  have hg : Good (divide (num 2) (mesh N)) (leafG N:ℂ) := by
    have he : leafG N = 2/(mesh N:ℝ) := by
      have hh := meshEq N
      unfold leafD at hh
      rw [show (2:ℝ)/mesh N = 2*(1/mesh N) by ring]
      linarith
    rw [he,Complex.ofReal_div,Complex.ofReal_ofNat]
    simpa only [Nat.cast_ofNat,Complex.ofReal_natCast] using (goodNum 2).divideNat (meshPos N)
  have hc : basePoint N k i - (centerLift N k i:ℂ) =
      (residual N k i:ℂ) + (basePoint N k i).im*Complex.I := by
    rw [Line.residual,Complex.ofReal_sub,Complex.ofReal_intCast]
    linear_combination -(Complex.re_add_im (basePoint N k i))
  have h := (Series.piGood.product ((centerGood N k i).plus
    (hg.product (goodPhase Fixed.sizePos a.val)))).product goodImag
  rw [hc] at h
  convert h using 1
  · rfl
  unfold Far.arg Nodal.fixed
  rw [Complex.ofReal_mul]
  ring

theorem kernelGood (N : ℕ) (k : LeafKey) (w : Bool) (i : ℕ) (hf : ¬poleDigit N k i)
    (a : Fin orders) : Good (kernel orders N w k i a.val) (leafTerm N k w i (Nodal.fixed a)) := by
  have hr : 1 ≤ growthR N := one_le_pow₀ (by norm_num)
  have hr' : 0 < growthR N := by linarith
  have hs : Sep (leafH N) (residual N k i) (leafG N) (8*growthR N) := by
    refine ⟨hPositive _,abs_sub_round _,le_of_not_ge hf,?_⟩
    rw [abs_of_pos (gPositive N),leafG]
    exact le_of_eq (by field_simp; ring)
  let v := wave (residual N k i) (leafG N) (Real.pi*(basePoint N k i).im) (Nodal.fixed a)
  have hd : leafH N/3 ≤ ‖1-v‖ := denomBound hs _ ((Nodal.inside a).trans (by linarith))
  have hp := hPositive N
  have hv : v ≠ 1 := by
    intro he
    rw [he,sub_self,norm_zero] at hd
    linarith
  have hq : ‖(1-v)⁻¹‖ ≤ ((1536*Short.radius N^2:ℕ):ℝ) := by
    rw [norm_inv]
    rw [← one_div]
    refine (one_div_le_one_div_of_le (by positivity) hd).trans_eq ?_
    push_cast
    rw [show (Short.radius N:ℝ) = growthR N from Line.radEq N,leafH]
    field_simp
    ring
  have h := expGood (positionGood N k i a)
  have hh : Good (mul (expCode (position orders N k i a.val))
      (expCode (position orders N k i a.val))) v := by
    unfold v wave Window.phase
    rw [pow_two]
    exact h.product h
  cases w
  · exact (hh.kernel hv hq).1
  · exact (hh.kernel hv hq).2

