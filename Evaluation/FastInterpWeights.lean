import FastSeedBank
import FastRegQuery
import FastInterpInt
namespace Rectangles.Analysis.Digits.Fast.Interp
open Line Line.Fixed Safe Far Finset
open Series (asC Fraction)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s n k d b : ℕ}


open Nodal (orders)
-- Generate just n inverse roots once. Every row uses the same table.


theorem rootError (a : ℕ) (j i : Fin orders) :
    ‖unpack a (table orders (roots orders a) j i)-phaseWeight j.val i‖ ≤ stepSize a := by
  let k := i.val*j.val
  have he : phaseWeight j.val i = (root orders ^ (k%orders))⁻¹ := by
    rw [phaseWeight,Nodal.fixed,← pow_mul,rootReduce Fixed.sizePos (i.val*j.val)]
  have hp : root orders ^ (k%orders) ≠ 0 := by
    apply pow_ne_zero
    exact Nodal.primitive.ne_zero Fixed.sizePos.ne'
  have hu : ‖(root orders ^ (k%orders))⁻¹‖ ≤ (↑(1:ℕ):ℝ) := by
    rw [← he,unitPhase,Nat.cast_one]
  rw [he]
  simp only [table,roots,Vector.getElem_ofFn]
  exact ((goodPhase Fixed.sizePos (k%orders)).inverse hp hu).accurate a


theorem massBound (v : Fin n → VecZ) (b : ℕ) (i : Fin n) :
    ‖unpack b (v i)‖ ≤ (mass n v:ℝ) := by
  rw [Center.scaleCast,norm_div, norm_pow,Complex.norm_ofNat]
  refine (div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_num))).trans ?_
  refine (Series.vectorGood _).bounded.trans ?_
  rw [mass,Fin.sum_ofFn]
  exact_mod_cast single_le_sum (f:=fun i => (Series.vector (v i)).bound)
    (fun _ _ => Nat.zero_le _) (mem_univ i)

noncomputable def coeff (a b : ℕ) (v : Words.Vector) (j : Fin orders) :=
  average fun i => unpack b (v i)*unpack a (table orders (roots orders a) j i)

theorem coeffError (a b : ℕ) (v : Words.Vector) (j : Fin orders) :
    ‖coeff a b v j - Fixed.component (fun i => unpack b (v i)) j.val‖ ≤
      (mass orders v:ℝ)*stepSize a := by
  apply avgError
  intro i
  rw [← mul_sub,norm_mul]
  exact mul_le_mul (massBound v b i) (rootError a j i) (norm_nonneg _) (Nat.cast_nonneg _)

end Rectangles.Analysis.Digits.Fast.Interp
