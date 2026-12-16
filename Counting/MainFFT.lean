import IntegerPowers
import SeedEngine
import SpreadCap
import IntegerPipeline

namespace Rectangles.Analysis.Line.MainFFT
open Fixed ZTransform Seeds
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

-- The two orders in the rational part share a single phase table.
def stages (M : ℕ) := 2+Nat.clog 2 M
def magnitude (M : ℕ) := 12*precision M+178
def bits (M : ℕ) := 2*stages M+(magnitude M+1)+(precision M+9)
def seedBits (M : ℕ) := bits M+(stages M+0+4)
def len (M : ℕ) := 2^stages M
def makePhase (M : ℕ) :=
  let H := seedBits M
  let z := digit H (common H) true (-2) (len M)
  (progression (len M) (bits M) (stages M+0+4) (2^H,0) z).2

def pass (M : ℕ) (t x : Array VecZ) :=
  build (2^bits M) (len M) t x (stages M) 0 1

def address (M i : ℕ) := (((i:ℤ)-(↑((M+1)/2:ℕ):ℤ)) % (len M:ℤ)).toNat

noncomputable section
variable {M i : ℕ} {x : Array VecZ}

theorem sizeEq (M : ℕ) : len M = Spread.size M := by
  rw [len,stages,pow_add]; rfl

theorem lenPos (M : ℕ) : 0 < len M := by unfold len; positivity

theorem widthBound (M : ℕ) : stages M ≤ precision M+2 ∧ bits M ≤ 15*precision M+192 ∧
    seedBits M ≤ 16*precision M+198 := by
  have h : Nat.clog 2 M ≤ precision M := Nat.clog_mono_right _ (by omega : M ≤ M+2)
  unfold seedBits bits stages magnitude
  omega

theorem getPhase (M i : ℕ) :
    ‖unpack (bits M) (phase (len M) (makePhase M) i) - (root (len M))⁻¹ ^ i‖ ≤
      stepSize (bits M) := by
  let L := len M
  let H := seedBits M
  have hl := lenPos M
  have hp := Poles.primitiveRoot hl
  have hz : (root (len M))⁻¹ ^ len M = 1 := by rw [inv_pow,hp.pow_eq_one,inv_one]
  have hn : ‖(root (len M))⁻¹‖ = 1 := by rw [norm_inv,hp.norm'_eq_one hl.ne',inv_one]
  have hv : unpack H (2^H,0) = 1 := by apply Complex.ext <;> simp [unpack]
  have hs := seedCorrect (axis:=true) H hl
    (by norm_num; omega : |(-2:ℤ)| ≤ 6*(len M:ℤ)) (by simp [argument])
  rw [rotationEq] at hs
  have hi := Nat.mod_lt i hl
  have ha := exportBound (B:=bits M) (g:=stages M+0+4) (d:=stages M) (e:=0)
    hv (by simp) hn.ge hs rfl
    (i:=i%len M) hi.le (by rw [hn,one_pow,pow_zero])
  rw [one_mul,SharedFFT.period hz] at ha
  rw [phase,makePhase]
  rw [(progressionSpec _ _ _ _ _).2.2 _ hi]
  exact ha

theorem dftEq (M i : ℕ) (u : ℕ → ℂ) :
    Radix.dft (stages M) (root (len M))⁻¹ u i = Spread.dft (Spread.size M) u i := by
  have hl : 2^stages M = Spread.size M := sizeEq M
  unfold Radix.dft Spread.dft
  rw [hl,sizeEq]
  apply Finset.sum_congr rfl
  intro j _
  rw [root,← Complex.exp_neg,← Complex.exp_nat_mul,← Complex.exp_nat_mul,Spread.osc,Spread.angleAt]
  push_cast
  congr 2
  ring

def close (M : ℕ) (w : Bool) (x : Array VecZ) :=
  ∀ j < len M, ‖unpack (bits M) (load x j) - Safe.wideUniformArray M w j‖ ≤ 2*stepSize (bits M)

theorem addressEq (M i : ℕ) : address M i =
    Spread.wrap (Spread.size M) (Spread.offset M i) := by rw [address,sizeEq]; rfl

theorem errorBudget (M : ℕ) :
    4^stages M * ((2:ℝ)^magnitude M + 1) * stepSize (bits M) ≤ stepSize (precision M+9) := by
  have h : (2:ℝ)^magnitude M + 1 ≤ 2^(magnitude M+1) := by
    rw [pow_succ]; linarith [one_le_pow₀ (n:=magnitude M) (by norm_num : (1:ℝ) ≤ 2)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity))
    (by unfold stepSize; positivity)).trans_eq ?_
  rw [stepSize,bits,stepSize,show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_add,pow_add]
  field_simp; simp only [pow_add]

theorem passError (hn : 2 ≤ M) (w : Bool) (hx : close M w x) (i : ℕ) :
    ‖unpack (bits M) (load (pass M (makePhase M) x).data (address M i)) -
      Safe.wideSampled M w i‖ ≤ stepSize (precision M+9) := by
  have hl := lenPos M
  have hp := Poles.primitiveRoot hl
  have hz : (root (len M))⁻¹ ^ len M = 1 := by rw [inv_pow,hp.pow_eq_one,inv_one]
  have hn' : ‖(root (len M))⁻¹‖ = 1 := by rw [norm_inv,hp.norm'_eq_one hl.ne',inv_one]
  have hi : address M i < 2^stages M := by
    rw [addressEq,show 2^stages M = Spread.size M from sizeEq M]
    exact Finset.mem_range.mp (Spread.wrapMem (Spread.sizePos M) _)
  rw [Safe.wideSampled,← addressEq,← dftEq]
  refine le_trans (ZTransform.error (bits M) (len M) (makePhase M) x (stages M) 0 1
    (u:=Safe.wideUniformArray M w) (A:=(2:ℝ)^magnitude M) (one_le_pow₀ (by norm_num)) hn' hz
    ?_ (fun j _ => Spread.uniformCap hn _ _) ?_ _ hi) (errorBudget M)
  · intro j; rw [one_mul]; exact getPhase _ _
  · intro j hj; rw [one_mul,zero_add]; exact hx j hj

end
end Rectangles.Analysis.Line.MainFFT
