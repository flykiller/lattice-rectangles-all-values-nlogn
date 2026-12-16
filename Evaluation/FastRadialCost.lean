import FastRadialRuns
namespace Rectangles.Analysis.Digits.Fast.Radial
open Line Line.Fixed Line.ZTransform Seeds
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b i c k m j a H R W n : ℕ} {w p : Bool}

def work (N W : ℕ) := (N.sqrt+1)*(128*W^2+2+(10*W+3))
def factor (A : ℕ) := 4*6*(128*A^2+10*A+5)

theorem count (hn : 2^32 ≤ N) : (N.sqrt+1)*precision N ≤ 6*N := by
  have hp : precision N ≤ 2*(N.sqrt+1) := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [mul_comm,pow_mul,sq]
    have hx : N.sqrt+1 < 2^(N.sqrt+1) := Nat.lt_two_pow_self
    nlinarith [Nat.lt_succ_sqrt N]
  have hs : 100 ≤ N.sqrt := Nat.le_sqrt.mpr (by omega)
  nlinarith [Nat.sqrt_le N,mul_le_mul_of_nonneg_left hp (Nat.zero_le (N.sqrt+1))]

def both (N W : ℕ) := 4*RootBank.steps N W + 4*work N W

theorem total (hn : 2^32 ≤ N) (A : ℕ) :
    let P := precision N
    let W := A*P
    let C := RootBank.charge A + factor A
    both N W ≤ C*N*P ∧ both N W*(6*W) ≤ (6*A*C)*N*P^2 := by
  intro P W C
  have hp : 0 < P := Nat.clog_pos (by decide) (by omega)
  have he : 128*W^2+2+(10*W+3) ≤ (128*A^2+10*A+5)*P^2 := by
    have hg : P ≤ P^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hp
    unfold W
    nlinarith only [hp,hg,Nat.mul_le_mul_left A hg]
  have hc : 4*work N W ≤ factor A*N*P := by
    have hh : (N.sqrt+1)*P ≤ 6*N := count hn
    have h := Nat.mul_le_mul_right ((128*A^2+10*A+5)*P) hh
    unfold work factor
    nlinarith only [h,Nat.mul_le_mul_left (N.sqrt+1) he]
  have ht : both N W ≤ C*N*P := by
    unfold both C
    rw [add_mul,add_mul]
    exact Nat.add_le_add (RootBank.total hn A).1 hc
  exact ⟨ht,(Nat.mul_le_mul_right _ ht).trans (le_of_eq (by unfold W; ring))⟩
