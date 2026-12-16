import Cutoff
import Stencil
import ScanCost
noncomputable section
namespace Rectangles.Analysis.Spread
open Finset Real Poles
open scoped Classical

def pad (N : ℕ) := 2 ^ Nat.clog 2 N
def size (N : ℕ) := 4 * pad N
def middle (N : ℕ) := (N+1)/2
def offset (N n : ℕ) := (n:ℤ) - middle N
def fill (N : ℕ) := (N:ℝ) / pad N
def width (N : ℕ) := ⌈(1+5*fill N)*precision N/8⌉₊
def angleAt (Q : ℕ) (m : ℤ) := -2 * π * m / Q
def wrap (Q : ℕ) (k : ℤ) := (k % (Q:ℤ)).toNat

theorem padBounds {N : ℕ} (hN : 2 ≤ N) : N ≤ pad N ∧ pad N < 2*N := by
  refine ⟨Nat.le_pow_clog (by decide : 1 < 2) N,?_⟩
  have ht := Nat.clog_pos (by decide : 1 < 2) hN
  have hp := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < N)
  have he : pad N = 2 ^ (Nat.clog 2 N).pred * 2 := by
    rw [← pow_succ]; exact congrArg (fun t : ℕ => 2^t) (Nat.succ_pred_eq_of_pos ht).symm
  omega

theorem fillBounds {N : ℕ} (hN : 2 ≤ N) : 1/2 < fill N ∧ fill N ≤ 1 := by
  obtain ⟨h1,h2⟩ := padBounds hN
  have hp : (0:ℝ) < pad N := by exact_mod_cast (show 0 < pad N by omega)
  rw [fill,div_lt_div_iff₀ (by norm_num) hp,div_le_iff₀ hp,one_mul]
  exact ⟨by rw [mul_comm]; exact_mod_cast h2,by exact_mod_cast h1⟩

theorem widthBounds {N : ℕ} (hN : 2 ≤ N) : 0 < width N ∧ width N ≤ precision N := by
  have hh : 0 < precision N := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have he := (fillBounds hN).2
  constructor
  · apply Nat.ceil_pos.mpr
    unfold fill
    positivity
  · apply Nat.ceil_le.mpr
    linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) (precision N)),
      Nat.cast_nonneg (α := ℝ) (precision N)]

theorem angleBound {N n : ℕ} (hn : 0 < n) (hu : n ≤ N) :
    |angleAt (size N) (offset N n)| ≤ π*fill N/4 := by
  have hm : 2*|offset N n| ≤ (N:ℤ) := by
    unfold offset middle
    rcases le_total (n:ℤ) (↑((N+1)/2:ℕ) : ℤ) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; omega
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; omega
  have h : 2*|(offset N n : ℝ)| ≤ N := by exact_mod_cast hm
  rw [angleAt,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (size N)),abs_mul,abs_mul,abs_neg,
    abs_of_pos pi_pos,abs_of_pos (by norm_num : (0:ℝ) < 2),size,Nat.cast_mul]
  norm_num
  rw [show π*fill N/4 = π*N/(4*(pad N:ℝ)) by unfold fill; ring]
  exact div_le_div_of_nonneg_right
    (by linarith only [mul_le_mul_of_nonneg_left h pi_pos.le]) (by positivity)

theorem wrapMem {Q : ℕ} (hq : 0 < Q) (k : ℤ) : wrap Q k ∈ range Q := by
  have hh := Int.emod_lt_of_pos k (by omega : 0 < (Q:ℤ))
  rw [mem_range,wrap]
  omega

theorem periodic {Q : ℕ} (hq : 0 < Q) (m k : ℤ) :
    osc (angleAt Q m) (wrap Q k) = osc (angleAt Q m) k := by
  have he : (wrap Q k:ℤ) = k - Q*(k/Q) := by
    rw [wrap,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),Int.emod_def]
  have hc : (wrap Q k:ℂ) = k - Q*((k/Q:ℤ):ℂ) := by exact_mod_cast he
  have hne : (Q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [osc,osc,angleAt]
  push_cast
  rw [hc,show -2 * (π:ℂ) * m / Q * Complex.I * ((k:ℂ) - Q*((k/Q:ℤ):ℂ)) =
      -2 * (π:ℂ) * m / Q * Complex.I * k +
        ((m*(k/Q) : ℤ):ℂ) * (2*π*Complex.I) by push_cast; field_simp; ring,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem exchange (Q : ℕ) (m k : ℤ) :
    osc (angleAt Q m) k = osc (angleAt Q k) m := by
  rw [osc,osc,angleAt,angleAt]
  push_cast
  congr 1
  ring

theorem bothWrap {Q : ℕ} (hq : 0 < Q) (m k : ℤ) :
    osc (angleAt Q (wrap Q m)) (wrap Q k) = osc (angleAt Q m) k := by
  rw [periodic hq,exchange]
  push_cast
  rw [periodic hq,exchange]

theorem sizePos (N : ℕ) : 0 < size N := by unfold size pad; positivity

variable {d : ℕ}
def position (N : ℕ) (u : U d) : ℝ := (size N:ℝ) * val u / d
def baseIndex (N : ℕ) (u : U d) := ⌊position N u⌋
def frac (N : ℕ) (u : U d) := Int.fract (position N u)
def indexAt (N : ℕ) (u : U d) (k : ℤ) := wrap (size N) (baseIndex N u+k)

theorem shiftPhase (N n : ℕ) (hd : 0 < d) (u : U d) :
    wave (primitivePhase u) n = wave (primitivePhase u) (middle N) *
      (osc (angleAt (size N) (offset N n)) (baseIndex N u) *
       osc (angleAt (size N) (offset N n)) (frac N u)) := by
  have he : (baseIndex N u : ℂ) + (frac N u:ℂ) = position N u := by
    exact_mod_cast Int.floor_add_fract (position N u)
  have hq : (size N:ℂ) ≠ 0 := by exact_mod_cast (sizePos N).ne'
  simp only [wave,primitivePhase,root,← Complex.exp_nat_mul,← Complex.exp_neg,osc,
    ← Complex.exp_add,← mul_add]
  congr 1
  push_cast
  rw [he]
  unfold position angleAt offset
  have hd0 : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp
  ring

def approxPhase (N n : ℕ) (u : U d) :=
  let a := angleAt (size N) (offset N n)
  wave (primitivePhase u) (middle N) * (osc a (baseIndex N u) * stencil (width N) a (frac N u))

def phaseBound (N : ℕ) : ℝ := 2*width N*(π*fill N/8)^(2*width N)

theorem approxPhaseError {N n : ℕ} (hN : 2 ≤ N) (hn : 0 < n) (hu : n ≤ N)
    (hd : 0 < d) (u : U d) :
    ‖wave (primitivePhase u) n - approxPhase N n u‖ ≤ phaseBound N := by
  have he : ‖wave (primitivePhase u) (middle N)‖ = 1 := by
    rw [wave,norm_pow,norm_inv,(primitivePhaseOrder hd u).norm'_eq_one hd.ne',inv_one,one_pow]
  rw [shiftPhase N n hd u,approxPhase,← mul_sub,← mul_sub,norm_mul,he,one_mul,norm_mul,
    normOsc,one_mul]
  have hw := (widthBounds hN).1
  refine (stencilError hw (Int.fract_nonneg _) (Int.fract_lt_one _).le _).trans ?_
  unfold phaseBound
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith only [angleBound hn hu]) _) (by positivity)

#print axioms approxPhaseError
end Rectangles.Analysis.Spread
