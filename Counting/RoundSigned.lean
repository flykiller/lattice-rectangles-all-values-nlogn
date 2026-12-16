import RoundBox
import RoundRow
noncomputable section
namespace Rectangles.Analysis.Line.Words
open Far Safe Fixed Finset
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
variable {N a i j n d b c : ℕ} {z : Build.Shape} {key : Build.Key}

theorem signedAfter {v : VecZ} (h : ‖unpack b v‖ ≤ 2^c*2^b) :
    fits (2*b+c+2) v := by
  have aux (a : ℤ) (ha : |(a:ℝ) / 2^b| ≤ ‖unpack b v‖) : |a| < (2:ℤ)^(2*b+c+2-1) := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^b)] at ha
    have hu := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^b)).mp (ha.trans h)
    rw [← pow_add,← pow_add] at hu
    exact_mod_cast hu.trans_lt
      (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (by omega : c+b+b < 2*b+c+2-1))
  exact ⟨aux _ (Complex.abs_re_le_norm (unpack b v)),aux _ (Complex.abs_im_le_norm (unpack b v))⟩

def rowSigned (N : ℕ) := 2*rowBits N+precision N+2

theorem rowFits (ha : a ≤ precision N) (hi : i < widthA N) (hj : j < widthA N)
    (hd : d ≤ 2) (hn : n ≤ N.sqrt) (p : Bool) (s : Fin Nodal.orders) :
    fits (rowSigned N) ((rowRun N a i j d p).getD n 0 s) := by
  apply signedAfter
  rw [rowReadout hn,unpackSum]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => (2:ℝ)^rowBits N) ?_).trans ?_)
  · intro l hl
    have h := rowCellCap ha hi hj hd ((show l+1 ≤ n from mem_range.mp hl).trans hn) p s
    rw [exactEncode h.1]
    exact h.2
  · rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (natSize hn) (by positivity)

theorem scanCap (g : FieldZ) (xs : List VecZ) (v s : VecZ)
    (hg : ∀ i ∈ xs, holds b (g i))
    (hv : v ∈ scanZ (encode b ∘ g) xs s) :
    ‖unpack b v‖ ≤ ‖unpack b s‖ + xs.length * (2:ℝ)^b := by
  induction xs generalizing s with
  | nil => simp [scanZ] at hv; simp [hv]
  | cons x xs ih =>
    rw [scanZ,List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact le_add_of_nonneg_right (by positivity)
    have hx := hg x List.mem_cons_self
    have hu := ih _ (fun i hi => hg i (List.mem_cons_of_mem _ hi)) hv
    rw [unpackAdd,Function.comp_apply,exactEncode hx.1] at hu
    rw [List.length_cons,Nat.cast_succ]
    linarith only [hu,norm_add_le (unpack b s) (g x),hx.2]

def boxSigned (N : ℕ) := 2*boxBits N+(8+2*scaleBits N)+2

theorem boxFits (hz : z ∈ shapeCodes N) (hk : key ∈ keysZ N globalCap)
    (t : OrderCode) (f : FieldNo) (v : VecZ) (hv : v ∈ boxRun N z key t f) :
    fits (boxSigned N) v := by
  have hh := scanCap (b:=boxBits N) (stored N z key f) (permZ (2^z.1) (2^z.2) t)
    v 0 (fun i hi => fieldCap hz hk (permPoint z t hi) f) hv
  rw [unpackZero,norm_zero,zero_add,permLength] at hh
  have hs : (boxGrid z).card ≤ 2^(8+2*scaleBits N) := by
    rw [pow_add,mul_comm 2 (scaleBits N),pow_mul]
    exact (mem_filter.mp hz).2.trans (Nat.mul_le_mul_right _ (by decide : 192 ≤ 2^8))
  exact signedAfter (hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)))

def rowSlope := 2*Nodal.orders+70
def rowIntercept := 38*Nodal.orders+20*rowGain+160
def boxSlope := 2*Nodal.orders+102+600*(Build.Q+Build.D+2)
def boxIntercept := 38*Nodal.orders+1418+20*boxGain+7800*(Build.Q+Build.D+2)

theorem widthAlgebra (p s o m r g : ℕ) (h : 10*s ≤ p+9) :
    let a := 64+5*p
    let l := (2*a+2)*m
    10*(2*((1+s)*o+r+(p+3)*2+1+p)+p+2) ≤ (2*o+70)*p+(38*o+20*r+160) ∧
    10*(2*(a+((1+s)*o+g+l+1)+l+l)+(8+2*s)+2) ≤
      (2*o+102+600*m)*p+(38*o+1418+20*g+7800*m) := by
  dsimp only
  constructor <;> nlinarith only [h,Nat.mul_le_mul_right o h]

theorem widths (N : ℕ) :
    10*rowSigned N ≤ rowSlope*precision N+rowIntercept ∧
    10*boxSigned N ≤ boxSlope*precision N+boxIntercept :=
  widthAlgebra (precision N) (scaleBits N) Nodal.orders (Build.Q+Build.D+2)
    rowGain boxGain (by unfold scaleBits; omega)
end Rectangles.Analysis.Line.Words
