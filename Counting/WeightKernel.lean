import IntegerPowers
import SeedEngine

namespace Rectangles.Analysis.WindowDigits
open Line Line.Fixed Seeds Set
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def sine (N H : ℕ) : ℤ :=
  max 0 (digit H (common H) true (15*(widthNum N:ℤ)) (512*N.sqrt)).2

def blend (D u a b : ℤ) := (D*a+u*b)/(D+u)

noncomputable section
def tau (N : ℕ) := Real.sin (15/16 * angle N)
def mix (t x y : ℝ) := (x+t*y)/(1+t)
variable {N H : ℕ} {t x y E : ℝ} {a b u D : ℤ}

theorem tauRange (hn : 2 ≤ N) : tau N ∈ Icc (0:ℝ) 1 := by
  have hk : 0 < (N.sqrt:ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hu : (widthNum N : ℝ) ≤ 16 * (N.sqrt:ℝ) := by
    exact_mod_cast (show widthNum N ≤ 16 * N.sqrt from min_le_left _ _)
  have hlo : 0 ≤ angle N := by unfold angle; positivity
  have hhi : angle N ≤ Real.pi/2 := by
    unfold angle
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hu Real.pi_pos.le]
  exact mem_Icc.mpr ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [Real.pi_pos]),Real.sin_le_one _⟩

theorem sineBound (hn : 2 ≤ N) (H : ℕ) :
    0 ≤ sine N H ∧ |(sine N H:ℝ) - 2^H*tau N| ≤ 1 := by
  let c : ℤ := 15*(widthNum N:ℤ)
  let d := 512*N.sqrt
  let z := digit H (common H) true c d
  have hd : 0 < d := Nat.mul_pos (by decide) (Nat.sqrt_pos.mpr (by omega))
  have hc : |c| ≤ 6*(d:ℤ) := by
    have hu : widthNum N ≤ 16*N.sqrt := min_le_left _ _
    unfold c d
    rw [abs_of_nonneg (by positivity)]
    omega
  have h := seedCorrect (axis:=true) H hd hc (by simp [argument])
  have hi := (Complex.abs_im_le_norm _).trans h
  have he : (Complex.exp (argument true c d)).im = tau N := by
    rw [Complex.exp_im]
    simp only [argument,ite_true,Real.exp_zero,one_mul,tau]
    congr 1
    unfold c d angle
    push_cast
    ring
  rw [Complex.sub_im,he] at hi
  change |(z.2:ℝ)/2^H - tau N| ≤ ((2:ℝ)^H)⁻¹ at hi
  rw [div_sub' (by positivity),abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^H),
    ← one_div,div_le_div_iff_of_pos_right (by positivity)] at hi
  refine ⟨le_max_left _ _,?_⟩
  change |(↑(max 0 z.2):ℝ)-2^H*tau N| ≤ 1
  have ht := (mem_Icc.mp (tauRange hn)).1
  have hp := mul_nonneg (show (0:ℝ) ≤ 2^H by positivity) ht
  rw [Int.cast_max,Int.cast_zero,abs_le]
  rw [abs_le] at hi
  constructor
  · linarith [le_max_right (0:ℝ) (z.2:ℝ)]
  · exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))

theorem blendRange (hd : 0 < D) (hu : 0 ≤ u) (ha : a ∈ Icc (0:ℤ) D)
    (hb : b ∈ Icc (0:ℤ) D) : blend D u a b ∈ Icc (0:ℤ) D := by
  obtain ⟨ha,ha'⟩ := mem_Icc.mp ha
  obtain ⟨hb,hb'⟩ := mem_Icc.mp hb
  refine mem_Icc.mpr ⟨Int.ediv_nonneg (by positivity) (by positivity),?_⟩
  apply Int.ediv_le_of_le_mul (by positivity)
  nlinarith

theorem mixRange (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    mix t x y ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hx,hx'⟩ := mem_Icc.mp hx
  obtain ⟨hy,hy'⟩ := mem_Icc.mp hy
  unfold mix
  exact mem_Icc.mpr ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩

theorem blendError (hd : 0 < D) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hs : |(u:ℝ)-D*t| ≤ 1) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (ha : |(a:ℝ)-D*x| ≤ E) (hb : |(b:ℝ)-D*y| ≤ E) :
    |(blend D u a b:ℝ)-D*mix t x y| ≤ E+2 := by
  have hf := floorDigit (D*a+u*b) (D+u) (by omega)
  let z := mix t x y
  have hz : z*(1+t) = x+t*y := div_mul_cancel₀ _ (by positivity)
  have hz1 := mem_Icc.mp (mixRange ht hx hy)
  have hy1 := mem_Icc.mp hy
  have h1 : |y-z| ≤ 1 := by unfold z; rw [abs_le]; constructor <;> linarith
  have hd' : (0:ℝ) < D := by exact_mod_cast hd
  have hu' : (0:ℝ) ≤ u := by exact_mod_cast hu
  have he : |(↑(D*a+u*b):ℝ)/↑(D+u:ℤ)-D*z| ≤ E+1 := by
    push_cast
    rw [div_sub' (by positivity),abs_div,abs_of_pos (by positivity : (0:ℝ) < D+u),
      div_le_iff₀ (by positivity)]
    have id : (D:ℝ)*a+u*b - (D+u)*(D*z) =
        D*((a:ℝ)-D*x) + u*((b:ℝ)-D*y) + D*((u:ℝ)-D*t)*(y-z) := by
      have h := congrArg (fun r : ℝ => (D:ℝ)^2*r) hz
      linarith only [h]
    rw [id]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos hd',abs_of_nonneg hu']
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hs hd'.le) h1 (abs_nonneg _) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left ha hd'.le,mul_le_mul_of_nonneg_left hb hu',h2,hu']
  exact (abs_sub_le _ _ _).trans ((add_le_add hf he).trans_eq (by ring))

end
end Rectangles.Analysis.WindowDigits
