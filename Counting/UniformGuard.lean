import Adaptive
noncomputable section
namespace Rectangles.Analysis.Safe
open Real Finset Poles Window
open scoped Classical
variable {N s j b : ℕ}

theorem placesBound (_hN : 2 ≤ N) : places N ≤ 2*precision N+73 := by
  have := exponentLinear N
  unfold places
  omega

theorem capSize (hN : 2 ≤ N) (hb : 0 < b) :
    0 ≤ geomCap N b ∧ geomCap N b ≤ 2*N := by
  obtain ⟨hl,hu,_⟩ := gridBounds N hN
  have hm : 0 < grid N := by omega
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hc : (grid N:ℝ) ≤ 4*N := by exact_mod_cast hu
  obtain ⟨hx,hy⟩ : 0 < boosted N ∧ boosted N < 1 := radiusUnit _ _ hm
  have hr : boosted N = exp (-depth N) := by
    unfold boosted radius depth
    push_cast
    congr 1
    ring
  have hp : 0 < depth N := by unfold depth; positivity
  have he : (depth N)⁻¹ ≤ N := by
    rw [inv_le_iff_one_le_mul₀ hp,depth,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hh : 36 ≤ 2*π*(2*((precision N:ℝ)+32)+5) := by
      linarith only [pi_gt_d4,mul_nonneg pi_pos.le (Nat.cast_nonneg (α := ℝ) (precision N))]
    linarith only [hc,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) N)]
  unfold geomCap
  have hh := pow_le_of_le_one hx.le hy.le hb.ne'
  refine ⟨inv_nonneg.mpr (by linarith), (inv_anti₀ (sub_pos.mpr hy) (sub_le_sub_left hh 1)).trans ?_⟩
  rw [hr]
  exact (radialInv hp).trans (by linarith)

end Rectangles.Analysis.Safe

namespace Rectangles.Analysis.Far
open Safe Finset Real Poles
variable {N : ℕ}

theorem depthGain (hN : 2 ≤ N) : 12 ≤ depth N*N := by
  have hg : 0 < (grid N:ℝ) := by exact_mod_cast (gridAll N).1
  have hc : (grid N:ℝ) ≤ 4*N := by exact_mod_cast (gridBounds N hN).2.1
  have hp : (2:ℝ) ≤ precision N := by
    have hu : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide : 1 < 2) _
    have hl : 2 ≤ precision N := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : precision N ≤ 1)
      omega
    exact_mod_cast hl
  have hh : 432 ≤ 2*π*(2*((precision N:ℝ)+32)+5) := by
    linarith only [pi_gt_d4,mul_le_mul_of_nonneg_left hp pi_pos.le]
  rw [depth,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hc,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) N)]

theorem reciprocalSquare (K : ℕ) (hk : 0 < K) :
    ∑ i ∈ indices K, 1/(i:ℝ)^2 ≤ 2 := by
  let f (i : ℕ) := -(i:ℝ)⁻¹
  have ht (i : ℕ) (hi : i ∈ indices K) : 1/(i:ℝ)^2 ≤ 2*(f (i+1)-f i) := by
    have hu : (1:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
    have hp : (0:ℝ) < i := by linarith
    unfold f
    push_cast
    field_simp
    linarith
  refine (sum_le_sum ht).trans ?_
  rw [← mul_sum,indices,sum_Ico_sub f (by omega)]
  have he : f (2*K) ≤ 0 := neg_nonpos.mpr (by positivity)
  have ho : f 1 = -1 := by simp [f]
  linarith

end Rectangles.Analysis.Far

namespace Rectangles.Analysis.Safe
open Real Finset Poles Window
variable {N s j b : ℕ}

theorem pointCap (hN : 2 ≤ N) (hb : 0 < b) (hu : b ≤ N.sqrt) :
    geomCap N b ≤ (N:ℝ)/b := by
  have hm := (gridAll N).1
  have hr : boosted N = exp (-depth N) := by
    unfold boosted radius depth
    push_cast
    congr 1
    ring
  have hy : 0 < (b:ℝ)*depth N := by unfold depth; positivity
  have hi : ((b:ℝ)*depth N)⁻¹ ≤ (N:ℝ)/12/b := by
    rw [inv_le_iff_one_le_mul₀ hy]
    field_simp
    linarith only [Far.depthGain hN]
  have hs : (2:ℝ)*b ≤ N := by
    have hh := Nat.sqrt_le' N
    exact_mod_cast (show 2*b ≤ N by
      by_cases h : 2 ≤ N.sqrt
      · exact (Nat.mul_le_mul h hu).trans (Nat.sqrt_le N)
      · omega)
  rw [geomCap,hr,← exp_nat_mul,mul_neg]
  refine (radialInv hy).trans ((add_le_add (le_refl 1) hi).trans ?_)
  field_simp
  linarith

theorem envelopeBound (hN : 2 ≤ N) : envelope N ≤ 4*(N:ℝ)^3 := by
  let K := N.sqrt
  let I := Icc 1 K
  have hk : 0 < K := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have he : (K:ℝ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hv (b : ℕ) (hb : b ∈ I) : termCap N b ≤
      2*(N:ℝ)^2*K + (N:ℝ)^3*(1/(b:ℝ)^2) := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hb
    have hh := pointCap hN hl hu
    have hp := (capSize hN hl).1
    have hq : geomCap N b ≤ N :=
      hh.trans (div_le_self (by positivity) (by exact_mod_cast hl))
    unfold termCap
    refine (mul_le_mul he (add_le_add
      (mul_le_mul_of_nonneg_left (show 1+geomCap N b ≤ 2*N by linarith)
        (Nat.cast_nonneg (α:=ℝ) K)) (pow_le_pow_left₀ hp hh 2))
        (by positivity) (by positivity)).trans_eq ?_
    ring
  have hs : I ⊆ indices K := by
    intro i hi
    have := mem_Icc.mp hi
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hsum : ∑ i ∈ I, 1/(i:ℝ)^2 ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
      (Far.reciprocalSquare _ hk)
  refine (sum_le_sum hv).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,show I.card = K by simp [I],← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (N:ℝ)^3),
    mul_le_mul_of_nonneg_left he (sq_nonneg (N:ℝ))]

theorem placesSharp (N : ℕ) : 125*places N ≤ 168*precision N+6420 := by
  have ht := Nat.mul_le_mul_left (2*precision N+69)
    (show 126*N ≤ 84*grid N by have := gridAll N; omega)
  unfold places
  by_contra! h
  have hu := Nat.mul_le_mul_right (grid N)
    (show 84*(2*precision N+69)+125 ≤ 125*exponentBits N by omega)
  nlinarith only [hu,ht,(exponentSandwich N).2]

def decayBits (N : ℕ) := 106*spanP N/25

theorem spanBudget (N : ℕ) :
    18 + 3*precision N + (precision N+1)/2 + places N ≤ decayBits N := by
  have := placesSharp N
  unfold decayBits spanP
  omega

def damping (N : ℕ) := 4*exp 7 / (2:ℝ)^(decayBits N)

theorem guardSmall (hN : 2 ≤ N) (hs : scaleD N s j ≤ damping N) :
    guardBound N s j ≤ allowance N := by
  have hp := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hn : (N:ℝ) ≤ 2^precision N := by exact_mod_cast precisionBound N
  have hk : (N.sqrt:ℝ) ≤ 2^((precision N+1)/2) := by
    have h : N.sqrt ≤ 2^((precision N+1)/2) := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      rw [← pow_mul]
      exact (Nat.sqrt_le' N).trans ((precisionBound N).trans
        (Nat.pow_le_pow_right (by decide) (by omega)))
    exact_mod_cast h
  have hc : 128*exp 7 ≤ (2:ℝ)^18 := by
    have hh := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 7
    rw [← exp_nat_mul] at hh
    norm_num at hh
    linarith
  rw [guardBound,allowance,le_div_iff₀ (by positivity)]
  have he := (mul_le_mul_of_nonneg_left (envelopeBound hN)
    (mul_nonneg (by norm_num) (scalePos N s j) : 0 ≤ 2*scaleD N s j))
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 4*(Nat.sqrt N:ℝ))).trans ?_
  calc
    _ ≤ 2*damping N*(4*(N:ℝ)^3)*(4*N.sqrt) := by
      have hd : 0 ≤ damping N := by unfold damping; positivity
      gcongr
    _ = 128*exp 7*(N:ℝ)^3*N.sqrt/(2:ℝ)^(decayBits N) := by unfold damping; ring
    _ ≤ _ := by
      rw [stepSize,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      refine le_trans (b := ((2:ℝ)^18*(2^precision N)^3*2^((precision N+1)/2))*2^places N) ?_ ?_
      · gcongr
      rw [← pow_mul,← pow_add,← pow_add,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by have := spanBudget N; omega)

end Rectangles.Analysis.Safe
