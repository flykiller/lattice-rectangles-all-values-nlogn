import FastRowCode
import FastCenterKernel
namespace Rectangles.Analysis.Digits.Fast.Center
open Line Line.Fixed Safe Far Line.ZTransform
open Series (Counted asC rawPhase factor)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s b k d j m i : ℕ} {w p : Bool}

theorem fetchEq (N m b : ℕ) (x : ℤ) (r : Row) (p : Bool) (d : ℕ) (T : Series.Tables) :
    fetch (init N m b) N x m r p d T =
      ⟨(run (prepare N m b) N x m r p d T).data,17,if d = 1 then 28 else 33⟩ := by
  simp only [fetch,init,setupEq,termEq,Nat.zero_add,run]
  rfl

theorem opsEq (a : Kernel) (N : ℕ) (x : ℤ) (m : ℕ) (r : Row) (p : Bool)
    (d : ℕ) (T : Series.Tables) :
    (fetch a N x m r p d T).ops = if d = 1 then 28 else 33 := by
  by_cases hd : d = 1 <;> cases p <;> simp only [fetch,evaluateTerm,bindEq,positionEq,
    hd,ite_true,ite_false,Bool.false_eq_true,squareEq,pureEq,scaledQuotientEq] <;> rfl

end Rectangles.Analysis.Digits.Fast.Center
