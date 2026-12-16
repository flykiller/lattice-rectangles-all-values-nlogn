import FastCellOps

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c R i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells
open Line
variable {x y : ℤ}

inductive Binary where
  | plus | minus | times | less | quotient | nearest

namespace Binary

def value (x y : ℤ) : Binary → ℤ
  | .plus => x+y
  | .minus => x-y
  | .times => x*y
  | .less => if x < y then 1 else 0
  | .quotient => x/y
  | .nearest => Fixed.nearest x y

def valid (y : ℤ) : Binary → Prop
  | .quotient | .nearest => 0 < y
  | _ => True

def emit (a c i j k : ℕ) : Binary → Code
  | .plus => stepAt a i j k (.op .add)
  | .minus => stepAt a i j k (.op .sub)
  | .times => stepAt a i j k .mul
  | .less => testAt i j k
  | .quotient => divideAt a c i j k
  | .nearest => roundAt a c i j k

def charge (a c i j k : ℕ) := i+j+k+15+floorTicks a c+ticks a

theorem small (o : Binary) (hx : Width.Small R x) (hy : Width.Small R y) (hv : o.valid y) :
    Width.Small (2*R+2) (o.value x y) := by
  cases o with
  | plus => exact (hx.sum hy).up (by omega)
  | minus => exact (hx.diff hy).up (by omega)
  | times => exact (hx.prod hy).up (by omega)
  | less =>
    rw [value]
    split
    · simpa only [pow_zero] using ((Width.powSmall 0).up (by omega : 0 ≤ 2*R+2))
    · exact TransferWidth.zero _
  | quotient => exact (hx.div hv).up (by omega)
  | nearest => exact (Width.rounding hx hy hv (by omega : R+2 ≤ 2*R+2)).output

end Binary

theorem Writes.within {u : Code} {d e : ℕ} (h : Writes m N s M u d k x) (hle : d ≤ e) :
    Writes m N s M u e k x := by
  obtain ⟨t,T,b,hu,hb,hf⟩ := h
  exact ⟨t,T,b,hu,hb.trans hle,hf⟩

theorem binarySpec (o : Binary) (g : Size N w a c) (h : Ready m N s M)
    (hi : i < N) (hj : j < N) (hk : k < N)
    (h1 : M i = (x:Word w)) (h2 : M j = (y:Word w))
    (hx : Width.Small R x) (hy : Width.Small R y) (hp : o.valid y)
    (hr : R+2 < c*precision N) :
    Writes m N s M (o.emit a c i j k) (Binary.charge a c i j k) k (o.value x y) := by
  unfold Binary.charge
  cases o with
  | plus =>
    refine (arithmeticAt (.op .add) g h hi hj hk ?_).within ?_
    · rw [Arithmetic.value,h1,h2,addEq,Binary.value,Int.cast_add]
    · rw [stepAtLen,Arithmetic.emit,Code.len,Block.len]
      omega
  | minus =>
    refine (arithmeticAt (.op .sub) g h hi hj hk ?_).within ?_
    · rw [Arithmetic.value,h1,h2,subEq,Binary.value,Int.cast_sub]
    · rw [stepAtLen,Arithmetic.emit,Code.len,Block.len]
      omega
  | times =>
    refine (arithmeticAt .mul g h hi hj hk ?_).within ?_
    · rw [Arithmetic.value,h1,h2,Binary.value,Int.cast_mul]
    · rw [stepAtLen,Arithmetic.emit]
      have := ticksEq a
      omega
  | less =>
    exact (testAtSpec g h hi hj hk h1 h2 hx hy (by omega)).within (by omega)
  | quotient =>
    exact (divideAtSpec g h hi hj hk h1 h2 hx hy hp (by omega)).within (by omega)
  | nearest =>
    exact (roundAtSpec g h hi hj hk h1 h2 hx hy hp hr).within (by omega)

end Cells

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
