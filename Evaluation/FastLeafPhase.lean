import FastCyclicRound
import FastCatalogMatrix
import FastLeafPole
import FastLeafCoordinates
import FixedInteger
namespace Rectangles.Analysis.Digits.Fast.LeafBank
open Line Line.Fixed Safe Far
open CyclicRow (Exact natural cosine sine cosineEq sineEq)
open Nodal (orders)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}

-- Rounding uses certified comparisons, including equality at a half-integer.
def digit (n b : ℕ) (u : Code) :=
  CyclicRow.nearest n (mul u (num (2^b))) (num 2) (2^b)

theorem digitEq {u : Code} {x : ℝ} (hn : 0 < n) (hu : Exact n u (2*x)) (hx : |x| ≤ 1) (b : ℕ) :
    digit n b u = round (x*2^b) := by
  have he : 2*x*((2^b:ℕ):ℝ)/(2:ℕ) = x*2^b := by push_cast; ring
  have ht : |2*x*((2^b:ℕ):ℝ)/(2:ℕ)| ≤ ((2^b:ℕ):ℝ) := by
    rw [he,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^b)]
    push_cast
    simpa using mul_le_mul_of_nonneg_right hx (show (0:ℝ) ≤ 2^b by positivity)
  rw [digit,CyclicRow.nearestEq hn (hu.times (natural n _)) (natural n 2)
    (by norm_num) _ ht,he]

def phaseAt (n b d i : ℕ) : VecZ :=
  let j := (n - (i*d)%n)%n
  (digit n b (cosine n j),digit n b (sine n j))

theorem reduceRoot (hn : 0 < n) (k : ℕ) : root n ^ (k%n) = root n ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k n,pow_add,pow_mul,(CyclicRow.primitiveRoot hn).pow_eq_one,
    one_pow,mul_one]

theorem phaseAtEq (b d : ℕ) (i : Fin orders) :
    phaseAt orders b d i.val = encode b (phaseWeight d i) := by
  let j := (orders-(i.val*d)%orders)%orders
  have hj : j < orders := Nat.mod_lt _ Fixed.sizePos
  have he : root orders ^ j = phaseWeight d i := by
    rw [phaseWeight,Nodal.fixed,← pow_mul,← reduceRoot Fixed.sizePos (i.val*d)]
    unfold j
    rw [reduceRoot Fixed.sizePos]
    have hn := (CyclicRow.primitiveRoot Fixed.sizePos).ne_zero Fixed.sizePos.ne'
    apply mul_right_cancel₀ (pow_ne_zero ((i.val*d)%orders) hn)
    rw [← pow_add,Nat.sub_add_cancel (Nat.mod_lt _ Fixed.sizePos).le,
      (CyclicRow.primitiveRoot Fixed.sizePos).pow_eq_one,inv_mul_cancel₀ (pow_ne_zero _ hn)]
  have hu : ‖root orders ^ j‖ = 1 := he ▸ unitPhase d i
  rw [← he,encode]
  exact Prod.ext (digitEq Fixed.sizePos (cosineEq hj) ((Complex.abs_re_le_norm _).trans_eq hu) b)
    (digitEq Fixed.sizePos (sineEq hj) ((Complex.abs_im_le_norm _).trans_eq hu) b)

def keepWidth (m n N : ℕ) := Catalogue.leafWidth m n N
def inputWidth (m n N : ℕ) := keepWidth m n N - 1 + 3 + Nat.clog 2 (Short.width N)
def phaseWidth (m n N : ℕ) := inputWidth m n N + (8+2*precision N)

theorem keepEq (N : ℕ) : keepWidth matrixBits orders N = keepBits N := rfl
theorem inputEq (N : ℕ) : inputWidth matrixBits orders N = inputBits N := by
  rw [inputWidth,keepEq,keepBits,Nat.add_sub_cancel]
  rfl
theorem phaseEq (N : ℕ) : phaseWidth matrixBits orders N = phaseBits N := by
  rw [phaseWidth,inputEq]
  rfl

