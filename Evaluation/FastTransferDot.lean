import FastCatalogArithmetic
import FastPoleCore
import FastRegQuery
import FastTransferMatrix
namespace Rectangles.Analysis.Digits.Fast.Transfer
open Line Line.Fixed Safe Far Finset Polynomial
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {N s m b : ℕ}

def dot (w : Weights) (v : NodesZ) :=
  (List.ofFn fun i => scaled (v i) (w.num i)).sum

noncomputable def values (b : ℕ) (v : NodesZ) : Values := fun i => unpack b (v i)

theorem scaledEq (b : ℕ) (x : VecZ) (a : ℤ) :
    unpack b (scaled x a) = unpack b x * (a:ℂ) := by
  apply Complex.ext <;> simp [unpack,scaled,Complex.mul_re,Complex.mul_im] <;> ring

theorem dotEq (b : ℕ) (j : ℕ) (v : NodesZ) :
    unpack b (dot (line j) v) / ((line j).den:ℂ) = (transformV (values b v)).coeff j := by
  rw [dot,Fin.sum_ofFn,unpackSum,Finset.sum_div,transformV,Lagrange.interpolate_apply,finsetSum_coeff]
  apply sum_congr rfl
  intro i _
  rw [scaledEq,mul_div_assoc,lineEq,coeff_C_mul]
  rfl


end Rectangles.Analysis.Digits.Fast.Transfer
