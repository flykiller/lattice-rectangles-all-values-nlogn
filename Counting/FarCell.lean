import Contour
noncomputable section
namespace Rectangles.Analysis.Far
open Real Window Metric
variable {H q g y D : ℝ} {z : ℂ}

def arg (q g y : ℝ) (z : ℂ) := (π:ℂ) * (q + g*z) + y*Complex.I
def wave (q g y : ℝ) (z : ℂ) := phase (arg q g y z)^2
def term (w : Bool) (q g y : ℝ) (z : ℂ) :=
  if w then moment (wave q g y z) else geom (wave q g y z)

structure Sep (H q g D : ℝ) : Prop where
  pos : 0 < H
  centered : |q| ≤ 1/2
  far : H ≤ |q|
  drift : |g| *D ≤ H/2

theorem denomBound (h : Sep H q g D) (y : ℝ) (hz : ‖z‖ ≤ D) :
    H/3 ≤ ‖1-wave q g y z‖ := by
  have hc : |π*q| ≤ π/2 := by
    rw [abs_mul,abs_of_pos pi_pos]
    linarith [mul_le_mul_of_nonneg_left h.centered pi_pos.le]
  have hs := Real.mul_le_sin (abs_nonneg _) hc
  rw [abs_mul,abs_of_pos pi_pos,← mul_assoc,div_mul_cancel₀ _ pi_pos.ne'] at hs
  have hsin : 2*H ≤ |sin (π*q)| := by
    rw [← abs_of_pos pi_pos,← abs_mul] at hs
    rcases le_total 0 (π*q) with hq|hq
    · rw [abs_of_nonneg hq] at hs
      linarith [h.far,le_abs_self (sin (π*q))]
    · rw [abs_of_nonpos hq,sin_neg] at hs
      linarith [h.far,neg_le_abs (sin (π*q))]
  have he : |π*q-(arg q g y z).re| ≤ π*(H/2) := by
    simp [arg,Complex.mul_re]
    rw [show π*q-π*(q+g*z.re) = -(π*(g*z.re)) by ring,abs_neg,abs_mul,abs_of_pos pi_pos,abs_mul]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm z).trans hz) (abs_nonneg _)).trans h.drift) pi_pos.le
  have hd := (abs_abs_sub_abs_le_abs_sub (sin (π*q)) (sin (arg q g y z).re)).trans
    ((lipschitzSin _ _).trans he)
  apply le_trans _ (away (arg q g y z))
  linarith [ (le_abs_self _).trans hd, mul_le_mul_of_nonneg_right pi_lt_d4.le h.pos.le,h.pos]

theorem termDiff (h : Sep H q g D) (y : ℝ) (w : Bool) :
    DifferentiableOn ℂ (term w q g y) (closedBall 0 D) := by
  have hw : Differentiable ℂ (wave q g y) := by
    unfold wave phase arg
    fun_prop
  have hn : ∀ z ∈ closedBall (0:ℂ) D, 1-wave q g y z ≠ 0 := by
    intro z hz
    exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith [h.pos])
      (denomBound h y (by simpa using hz)))
  cases w
  · exact hw.differentiableOn.div ((differentiableOn_const (1:ℂ)).sub hw.differentiableOn) hn
  · exact hw.differentiableOn.div (((differentiableOn_const (1:ℂ)).sub hw.differentiableOn).pow 2)
      (fun z hz => pow_ne_zero _ (hn z hz))

def capF (w : Bool) (H : ℝ) := if w then 12/H^2 else 4/H
theorem termBound (h : Sep H q g D) (y : ℝ) (w : Bool) (hz : ‖z‖ ≤ D) :
    ‖term w q g y z‖ ≤ capF w H := by
  have hp := h.pos
  have hd := denomBound h y hz
  have h1 : 0 < ‖1-wave q g y z‖ := by linarith
  have hv := norm_sub_le (1:ℂ) (1-wave q g y z)
  rw [sub_sub_cancel,norm_one] at hv
  have ht : ‖geom (wave q g y z)‖ ≤ 4/H := by
    rw [geom,norm_div,div_le_div_iff₀ h1 hp]
    have hu : H ≤ 1 := by linarith [h.far,h.centered]
    nlinarith [mul_le_mul_of_nonneg_right hu h1.le,mul_le_mul_of_nonneg_right hv hp.le]
  cases w
  · exact ht
  · change ‖wave q g y z / (1-wave q g y z)^2‖ ≤ 12/H^2
    rw [sq,← div_div, norm_div]
    refine (div_le_div₀ (by positivity) ht (by positivity : 0 < H/3) hd).trans_eq ?_
    field_simp
    ring

theorem cellError (h : Sep H q g D) (y : ℝ) (w : Bool) (hd : 1 < D)
    {d : ℕ} {v : Fin (d+1) → ℂ} (hv : Function.Injective v) (hs : ∀ i, ‖v i‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖(Lagrange.interpolate Finset.univ v (term w q g y ∘ v)).eval z - term w q g y z‖ ≤
      D*((2/(D-1))^(d+1) * ((D-1)⁻¹*capF w H)) := by
  have hp := h.pos
  have hc : 0 ≤ capF w H := by unfold capF; split <;> positivity
  simpa only [mul_one] using contour _ (termDiff h y w) hc
    (fun x hx => termBound h y w (by simpa using (sphere_subset_closedBall hx : x ∈ closedBall 0 D)))
    hv (by norm_num : (0:ℝ) ≤ 1) hd (by simpa using hz : dist z 0 ≤ 1)
    (fun i => by simpa using hs i)

def numerator : Fin 37 → ℕ := ![472, 4247, 11768, 22981, 37807, 56138, 77841, 102762, 130720, 161513, 194920, 230700, 268595, 308333, 349627, 392179, 435683, 479825, 524288, 568751, 612893, 656397, 698949, 740243, 779981, 817876, 853656, 887063, 917856, 945814, 970735, 992438, 1010769, 1025595, 1036808, 1044329, 1048104]

theorem sorted : StrictMono numerator := by
  apply Fin.strictMono_iff_lt_succ.mpr
  decide

def fixed : Nodes := fun i => (((numerator i:ℝ) / 524288 - 1:ℝ) : ℂ)
theorem distinct : Function.Injective fixed := by
  intro i j h
  apply sorted.injective
  unfold fixed at h
  have hh := Complex.ofReal_injective h
  exact_mod_cast (show (numerator i : ℝ) = numerator j by linarith)

theorem inside (i : Fin 37) : ‖fixed i‖ ≤ 1 := by
  have hu : ∀ j, numerator j ≤ 1048576 := by decide
  have hh : (numerator i:ℝ) ≤ 1048576 := by exact_mod_cast hu i
  rw [fixed,Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (numerator i)]

theorem farBound (h : Sep H q g D) (y : ℝ) (w : Bool) (hd : 2 ≤ D) (hz : ‖z‖ ≤ 1) :
    ‖(Lagrange.interpolate Finset.univ fixed (term w q g y ∘ fixed)).eval z - term w q g y z‖ ≤
      2*(4/D)^37 * capF w H := by
  have hp := h.pos
  have hc : 0 ≤ capF w H := by unfold capF; split <;> positivity
  have hd' : 0 < D-1 := by linarith
  have hd0 : 0 < D := by linarith
  have hb : 2/(D-1) ≤ 4/D := by rw [div_le_div_iff₀ hd' hd0]; linarith
  have he : D/(D-1) ≤ 2 := by rw [div_le_iff₀ hd']; linarith
  refine (cellError h y w (by linarith) distinct inside hz).trans ?_
  calc
    _ = D/(D-1) * (2/(D-1))^37 * capF w H := by rw [div_eq_mul_inv D]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul he (pow_le_pow_left₀ (by positivity) hb _) (by positivity) (by norm_num)) hc

namespace Wide
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
def numerator : Fin 94 → ℕ := ![73, 659, 1829, 3583, 5918, 8833, 12323, 16384, 21014, 26205, 31952, 38250, 45090, 52465, 60368, 68788, 77717, 87145, 97062, 107455, 118314, 129626, 141380, 153560, 166155, 179150, 192530, 206281, 220387, 234833, 249602, 264677, 280043, 295681, 311575, 327706, 344056, 360609, 377343, 394242, 411287, 428457, 445734, 463100, 480533, 498016, 515527, 533049, 550560, 568043, 585476, 602842, 620119, 637289, 654334, 671233, 687967, 704520, 720870, 737001, 752895, 768533, 783899, 798974, 813743, 828189, 842295, 856046, 869426, 882421, 895016, 907196, 918950, 930262, 941121, 951514, 961431, 970859, 979788, 988208, 996111, 1003486, 1010326, 1016624, 1022371, 1027562, 1032192, 1036253, 1039743, 1042658, 1044993, 1046747, 1047917, 1048503]

theorem sorted : StrictMono numerator := by
  apply Fin.strictMono_iff_lt_succ.mpr
  decide

def fixed : Fin 94 → ℂ := fun i => (((numerator i:ℝ) / 524288 - 1:ℝ) : ℂ)
theorem distinct : Function.Injective fixed := by
  intro i j h
  apply sorted.injective
  unfold fixed at h
  have hh := Complex.ofReal_injective h
  exact_mod_cast (show (numerator i : ℝ) = numerator j by linarith)

theorem inside (i : Fin 94) : ‖fixed i‖ ≤ 1 := by
  have hu : ∀ j, numerator j ≤ 1048576 := by decide
  have hh : (numerator i:ℝ) ≤ 1048576 := by exact_mod_cast hu i
  rw [fixed,Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (numerator i)]

theorem farBound (h : Sep H q g D) (y : ℝ) (w : Bool) (hd : 2 ≤ D) (hz : ‖z‖ ≤ 1) :
    ‖(Lagrange.interpolate Finset.univ fixed (term w q g y ∘ fixed)).eval z - term w q g y z‖ ≤
      2*(4/D)^94 * capF w H := by
  have hp := h.pos
  have hc : 0 ≤ capF w H := by unfold capF; split <;> positivity
  have hd' : 0 < D-1 := by linarith
  have hd0 : 0 < D := by linarith
  have hb : 2/(D-1) ≤ 4/D := by rw [div_le_div_iff₀ hd' hd0]; linarith
  have he : D/(D-1) ≤ 2 := by rw [div_le_iff₀ hd']; linarith
  refine (cellError h y w (by linarith) distinct inside hz).trans ?_
  calc
    _ = D/(D-1) * (2/(D-1))^94 * capF w H := by rw [div_eq_mul_inv D]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul he (pow_le_pow_left₀ (by positivity) hb _) (by positivity) (by norm_num)) hc

end Wide
end Rectangles.Analysis.Far
