import FastPrepRoundCompute

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 370000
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

theorem matchInverse {a : PairZ} {z : ℂ} {d : ℕ} (hn : 0 < l) (hd : 0 < d)
    (hu : CyclicRow.Rep l d a z) (hz : 1/16 ≤ ‖z‖) (b : ℕ) :
    inverse l d b a = CyclicRow.invert l d b a := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hq : 0 < ‖z‖ := by linarith
  have hv : 0 < (‖z‖*(d:ℝ))^2 := by positivity
  have hi : ‖z⁻¹‖ ≤ 16 := by
    rw [norm_inv,inv_le_comm₀ hq (by norm_num),← one_div]; exact hz
  have hs (x : ℝ) (hx : |x| ≤ ‖z⁻¹‖) : |x*2^b| ≤ ((16*2^b:ℕ):ℝ) := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^b)]
    push_cast
    exact mul_le_mul_of_nonneg_right (hx.trans hi) (by positivity)
  have he : z.re*d * ((d*2^b:ℕ):ℝ) / (‖z‖*(d:ℝ))^2 = (z⁻¹).re * 2^b := by
    rw [Complex.inv_re,Complex.normSq_eq_norm_sq]
    push_cast
    field_simp
  have hf : ((↑(0:ℕ):ℝ)-z.im*d) * ((d*2^b:ℕ):ℝ) / (‖z‖*(d:ℝ))^2 = (z⁻¹).im * 2^b := by
    rw [Complex.inv_im,Complex.normSq_eq_norm_sq]
    push_cast
    field_simp
    ring
  rw [inverse,CyclicRow.invert]
  rw [equal hn (hu.re.times (CyclicRow.natural l _)) hu.magEq hv (by
        rw [he]; exact hs _ (Complex.abs_re_le_norm _)),
    equal hn (((CyclicRow.natural l 0).minus hu.im).times (CyclicRow.natural l _)) hu.magEq hv (by
        rw [hf]; exact hs _ (Complex.abs_im_le_norm _))]
end Rounding
end Algebraic
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
