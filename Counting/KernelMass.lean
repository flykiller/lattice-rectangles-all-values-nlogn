import Scatter
noncomputable section
namespace Rectangles.Analysis.Spread
open Finset Real Poles Counts
open scoped Classical

variable {d k a j : ℕ}

theorem rootCard (hd : 0 < d) : (roots d).card = d := by
  rw [roots,card_image_of_injOn (rootInj hd),card_range]

theorem rootUnit (hd : 0 < d) {r : ℂ} (h : r ∈ roots d) : ‖r‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one ((rootMem hd _).mp h) hd.ne'

theorem rootDistance (hd : 0 < d) (hk : 2*k ≤ d) :
    4*k/(d:ℝ) ≤ ‖1-root d^k‖ := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hn : ‖root d^k‖ = 1 := by rw [norm_pow,(primitiveRoot hd).norm'_eq_one hd.ne',one_pow]
  let x := 2*π*k/d
  have hx : |x| ≤ π := by
    rw [abs_of_nonneg (by unfold x; positivity : 0 ≤ x)]
    unfold x
    rw [div_le_iff₀ hp]
    have h : 2*(k:ℝ) ≤ d := by exact_mod_cast hk
    linarith only [mul_le_mul_of_nonneg_left h pi_pos.le]
  have hr : (root d^k).re = cos x := by
    rw [root,← Complex.exp_nat_mul,Complex.exp_re]
    simp [x,Complex.div_re,Complex.div_im]
    congr 1
    field_simp

  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm (root d^k),hn,one_mul,
    Complex.conj_re,hr,Complex.normSq_one]
  have he : (4*k/(d:ℝ))^2 = 4/π^2*x^2 := by
    unfold x
    have := pi_pos
    field_simp
    ring
  rw [he]
  have hb := cos_le_one_sub_mul_cos_sq hx
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [hb]

theorem geomFirst (hk : 0 < k) (hl : 2*k ≤ d) :
    ‖geom (root d ^ k)‖ ≤ d*(k:ℝ)⁻¹ := by
  have hd : 0 < d := by omega
  have hn : ‖root d^k‖ = 1 := by rw [norm_pow,(primitiveRoot hd).norm'_eq_one hd.ne',one_pow]
  have he := rootDistance hd hl
  have hp : (0:ℝ) < 4*k/d := by positivity
  rw [geom,norm_div,hn,one_div]
  refine (inv_anti₀ hp he).trans ?_
  have h : (0:ℝ) < k := by exact_mod_cast hk
  field_simp
  norm_num

theorem geomTwo (hk : 0 < k) (hl : k < d) :
    ‖geom (root d ^ k)‖ ≤ d*((k:ℝ)⁻¹+((d-k:ℕ):ℝ)⁻¹) := by
  have hd : 0 < d := by omega
  rw [mul_add]
  by_cases h : 2*k ≤ d
  · exact (geomFirst hk h).trans (le_add_of_nonneg_right (by positivity))
  have hr : ‖root d ^ k‖ = 1 := by rw [norm_pow,(primitiveRoot hd).norm'_eq_one hd.ne',one_pow]
  have hs : ‖root d ^ (d-k)‖ = 1 := by rw [norm_pow,(primitiveRoot hd).norm'_eq_one hd.ne',one_pow]
  have he : ‖1-root d^k‖ = ‖1-root d^(d-k)‖ := by
    rw [← mul_one ‖1-root d^k‖,← hs,← norm_mul,sub_mul,one_mul,← pow_add,
      Nat.add_sub_of_le hl.le,(primitiveRoot hd).pow_eq_one,norm_sub_rev]
  have hf : ‖geom (root d^k)‖ = ‖geom (root d^(d-k))‖ := by
    rw [geom,geom,norm_div,norm_div,hr,hs,he]
  rw [hf]
  exact (geomFirst (by omega : 0 < d-k) (by omega : 2*(d-k) ≤ d)).trans
    (le_add_of_nonneg_left (by positivity))

theorem geomRoots (hd : 0 < d) :
    (∑ r ∈ roots d, ‖geom r‖) ≤ 2*d*H d := by
  rw [roots,sum_image (rootInj hd)]
  have he : range d = insert 0 (Ico 1 d) := by ext; simp; omega
  rw [he,sum_insert (by simp),pow_zero,show geom 1 = 0 by simp [geom],norm_zero,zero_add]
  refine (sum_le_sum (fun k hk =>
    geomTwo (mem_Ico.mp hk).1 (mem_Ico.mp hk).2)).trans ?_
  rw [← mul_sum,sum_add_distrib]
  have hr : (∑ k ∈ Ico 1 d, ((d-k:ℕ):ℝ)⁻¹) = ∑ k ∈ Ico 1 d, (k:ℝ)⁻¹ := by
    refine sum_bij' (fun k _ => d-k) (fun k _ => d-k) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    all_goals intro k hk; rw [mem_Ico] at hk; try rw [mem_Ico]
    all_goals omega
  rw [hr]
  have hl : (∑ k ∈ Ico 1 d, (k:ℝ)⁻¹) ≤ H d :=
    sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self (fun _ _ _ => by positivity)
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) d)]

theorem harmonicMono {m n : ℕ} (h : m ≤ n) : H m ≤ H n :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h) (fun _ _ _ => by positivity)

theorem harmonicPos (n : ℕ) : 0 ≤ H n :=
  sum_nonneg (fun _ _ => by positivity)

theorem powerFibers (ha : 0 < a) (hj : 0 < j) (v : ℂ) :
    ((roots a).filter (fun r => r^j = v)).card ≤ a.gcd j := by
  let S := (roots a).filter (fun r => r^j = v)
  by_cases hs : S.Nonempty
  · obtain ⟨b,hb⟩ := hs
    obtain ⟨hr,he⟩ := mem_filter.mp hb
    have hz := rootNZ ha hr
    rw [← rootCard (Nat.gcd_pos_of_pos_left j ha),← commonRoots ha hj]
    apply card_le_card_of_injOn (fun r => r / b)
    · intro r h
      obtain ⟨hm,hv⟩ := mem_filter.mp h
      change r / b ∈ roots a ∩ roots j
      rw [mem_inter,rootMem ha,rootMem hj,div_pow,div_pow,(rootMem ha _).mp hm,
        (rootMem ha _).mp hr,hv,← he,div_self (pow_ne_zero _ hz),div_one]
      exact ⟨rfl,rfl⟩
    · exact fun _ _ _ _ h => (div_left_inj₀ hz).mp h
  · change S.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hs,card_empty]; omega

theorem poweredGeom (ha : 0 < a) (hj : 0 < j) :
    (∑ r ∈ roots a, ‖geom (r^j)‖) ≤ 2*a*H a := by
  let g := a.gcd j
  let m := a/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left j ha
  have hv : g ∣ a := Nat.gcd_dvd_left _ _
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd ha hv) hg
  have hgm : g*m = a := Nat.mul_div_cancel' hv
  have hp (r : ℂ) (hr : r ∈ roots a) : r^j ∈ roots m := by
    obtain ⟨k,hk⟩ := (show g ∣ j from Nat.gcd_dvd_right _ _)
    rw [rootMem hm,← pow_mul,hk,mul_right_comm,hgm,pow_mul,(rootMem ha _).mp hr,one_pow]
  rw [← sum_fiberwise_of_maps_to hp]
  calc
    _ ≤ ∑ v ∈ roots m, (g:ℝ)*‖geom v‖ := by
      apply sum_le_sum
      intro v _
      refine le_trans (b := ∑ _r ∈ (roots a).filter (fun r => r^j = v), ‖geom v‖) ?_ ?_
      · apply le_of_eq; apply sum_congr rfl
        intro r hr
        rw [(mem_filter.mp hr).2]
      · rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (powerFibers ha hj v)) (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      have h := (geomRoots hm).trans (mul_le_mul_of_nonneg_left
        (harmonicMono (show m ≤ a from Nat.div_le_self _ _)) (by positivity))
      refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) g)).trans_eq ?_
      have he : (g:ℝ)*m = a := by exact_mod_cast hgm
      linear_combination 2*H a * he

theorem momentReal {z : ℂ} (hz : ‖z‖ = 1) :
    (moment (1/z)).re = -‖moment z‖ := by
  have hn := norm_ne_zero_iff.mp (by rw [hz]; norm_num : ‖z‖ ≠ 0)
  by_cases he : z = 1
  · simp [moment,he]
  have h : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  have h0 : 1-1/z ≠ 0 := sub_ne_zero.mpr (Ne.symm (fun e => he ((div_eq_one_iff_eq hn).mp e).symm))
  have hn1 : z-1 ≠ 0 := sub_ne_zero.mpr he
  have hi : moment (1/z) = moment z := by
    unfold moment
    field_simp
    ring
  have hm : moment z = -1 / ((‖1-z‖:ℝ):ℂ)^2 := by
    rw [← Complex.ofReal_pow,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,map_sub,
      map_one,← Complex.inv_eq_conj hz,moment]
    have h2 : 1-z⁻¹ ≠ 0 := by simpa only [one_div] using h0
    field_simp
    ring
  rw [hi,hm]
  norm_cast
  simp [norm_pow,div_eq_mul_inv]

theorem momentRoots (hd : 0 < d) :
    (∑ r ∈ roots d, ‖moment r‖) = ((d:ℝ)^2-1)/12 := by
  have hh := congrArg Complex.re (singularPartner hd (one_pow d : (1:ℂ)^d = 1)).2
  rw [Complex.re_sum,sum_congr rfl (fun r hr => momentReal (rootUnit hd hr)),sum_neg_distrib] at hh
  have he : (((1:ℂ)-(d:ℂ)^2)/12).re = (1-(d:ℝ)^2)/12 := by norm_cast
  rw [he] at hh
  linarith

theorem poweredMoment (ha : 0 < a) (hj : 0 < j) :
    (∑ r ∈ roots a, ‖moment (r^j)‖) ≤ (a:ℝ)^2/12 := by
  let g := a.gcd j
  let m := a/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left j ha
  have hv : g ∣ a := Nat.gcd_dvd_left _ _
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd ha hv) hg
  have hgm : g*m = a := Nat.mul_div_cancel' hv
  have hp (r : ℂ) (hr : r ∈ roots a) : r^j ∈ roots m := by
    obtain ⟨k,hk⟩ := (show g ∣ j from Nat.gcd_dvd_right _ _)
    rw [rootMem hm,← pow_mul,hk,mul_right_comm,hgm,pow_mul,(rootMem ha _).mp hr,one_pow]
  rw [← sum_fiberwise_of_maps_to hp]
  calc
    _ ≤ ∑ v ∈ roots m, (g:ℝ)*‖moment v‖ := by
      apply sum_le_sum
      intro v _
      refine le_trans (b := ∑ _r ∈ (roots a).filter (fun r => r^j = v), ‖moment v‖) ?_ ?_
      · apply le_of_eq; apply sum_congr rfl
        intro r hr
        rw [(mem_filter.mp hr).2]
      · rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (powerFibers ha hj v)) (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum,momentRoots hm]
      have he : (g:ℝ)*m = a := by exact_mod_cast hgm
      have hh : (1:ℝ) ≤ g := by exact_mod_cast hg
      rw [← he,mul_pow]
      linarith only [mul_le_mul_of_nonneg_right (show (g:ℝ) ≤ (g:ℝ)^2 by nlinarith)
        (sq_nonneg (m:ℝ)),hh]

theorem geomViaMoment (ha : 0 < a) (hj : 0 < j) :
    (∑ r ∈ roots a, ‖geom (r^j)‖) ≤ a + (a:ℝ)^2/12 := by
  have he (r : ℂ) (hr : r ∈ roots a) :
      ‖geom (r^j)‖ ≤ 1 + ‖moment (r^j)‖ := by
    have hh : ‖moment (r^j)‖ = ‖geom (r^j)‖^2 := by
      rw [geom,moment,norm_div,norm_div,norm_pow,norm_pow,rootUnit ha hr,one_pow,div_pow,one_pow]
    rw [hh]
    nlinarith [sq_nonneg (‖geom (r^j)‖ - 1)]
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,rootCard ha]
  exact add_le_add le_rfl (poweredMoment ha hj)

#print axioms poweredMoment
end Rectangles.Analysis.Spread
