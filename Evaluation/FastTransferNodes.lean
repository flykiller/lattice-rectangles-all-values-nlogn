import FastBoxError
namespace Rectangles.Analysis.Digits.Fast.Transfer
open Line Line.Fixed Safe Far Finset Polynomial
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {N s m b : ℕ}

def node (N t m : ℕ) (j : Fin 94) : ℕ × ℕ :=
  let u := 16*N.sqrt*m
  let k := t*u / (2^Nat.clog 2 ((3*N+1)/2+1))
  (1048576*k + Wide.numerator j,1048576*u)

theorem nodeEq (N t m : ℕ) (j : Fin 94) :
    ((node N t m j).1:ℝ)/(node N t m j).2 = nodeAngle N t m j := by
  let u := 16*N.sqrt*m
  have he : cellNumber N t m = t*u / (2^Nat.clog 2 ((3*N+1)/2+1)) := by
    have hg : (Short.modulus N:ℝ) = grid N := by simp [Short.modulus,grid]
    have hq : 0 < Short.modulus N := by unfold Short.modulus; positivity
    have hx : (Strip.cellCount N m:ℝ) = (uniformPlan N m).J := by simp [Strip.cellCount,uniformPlan]
    have hf : ⌊(t:ℝ)/grid N * (uniformPlan N m).J⌋ =
        (t*Strip.cellCount N m)/Short.modulus N := by
      rw [← hg,← hx,div_mul_eq_mul_div,← Int.cast_natCast (R:=ℝ) t,← Int.cast_mul]
      exact floorRatio _ _ hq
    have h : (t*Strip.cellCount N m)/Short.modulus N =
        ((t*u / (2^Nat.clog 2 ((3*N+1)/2+1)):ℕ):ℤ) := by
      simp only [u,Strip.cellCount,Short.modulus,Int.natCast_ediv, Nat.cast_mul,
        Nat.cast_ofNat,Nat.cast_pow]
    rw [cellNumber,← Int.floor_toNat,hf,h,Int.toNat_natCast]
  rw [nodeFrac,he]
  rfl

end Rectangles.Analysis.Digits.Fast.Transfer
