import UniformGuard
noncomputable section
namespace Rectangles.Analysis.Safe
open Real Finset Poles Window Geometry
open scoped Classical
variable {N s j n : ℕ}

def safeArg (N s j : ℕ) : ℂ :=
  ↑(π * centered N s j) + ↑((j:ℝ)*depth N/2) * Complex.I

theorem safePointExp (N s j : ℕ) :
    safePoint N s ^ j = phase (safeArg N s j)^2 := by
  have he : (boosted N : ℂ) = Complex.exp (-(depth N : ℂ)) := by
    rw [← Complex.ofReal_neg,← Complex.ofReal_exp]
    unfold boosted radius depth
    push_cast
    congr 2
    ring
  rw [safePoint,he,root,phase,← Complex.exp_nat_mul,← Complex.exp_add,← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul]
  let q := round (turns N s j)
  have heq : (j : ℂ) * (-(depth N : ℂ) +
        s * (2 * ↑π * Complex.I / grid N)) =
      (↑(2:ℕ) : ℂ) * (safeArg N s j * Complex.I) +
        q * (2 * ↑π * Complex.I) := by
    unfold safeArg centered
    unfold q
    unfold turns
    push_cast
    rw [add_mul _ (_*Complex.I) Complex.I,mul_assoc _ Complex.I Complex.I,Complex.I_mul_I]
    ring
  rw [heq,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem alphaFloor : 106/25 ≤ alpha (13/15) := by
  have hp : 0 < 16*log 2 := by linarith [log_two_gt_d9]
  rw [alpha,kappa,le_div_iff₀ hp]
  linarith only [pi_gt_d4,log_two_lt_d9]

theorem inactiveScale (hN : 2 ≤ N) (ha : ¬ active N s j) : scaleD N s j ≤ damping N := by
  have hp := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hc : |π * centered N s j| ≤ π/2 := by
    rw [abs_mul,abs_of_pos pi_pos]
    exact (mul_le_mul_of_nonneg_left (abs_sub_round _) pi_pos.le).trans_eq (by ring)
  have hh : 32*spanP N ≤ Nat.sqrt N := by
    by_contra h
    have he : angle N = π/2 := by
      rw [angle,widthNum,ite_eq_right h,min_self]
      push_cast
      field_simp
      ring
    exact ha (hc.trans_eq he.symm)
  obtain ⟨hl,hu,hs,hw⟩ := spanAngle hh
  have hm : (order N:ℝ)+1 = Nat.sqrt N := by exact_mod_cast orderEq N (by omega)
  have hA : Arc (order N) (angle N) (safeArg N s j) := by
    refine ⟨hl,hu,by rw [hm]; exact hs,?_,?_,?_⟩
    · simpa [safeArg] using (le_of_not_ge ha : angle N ≤ |π * centered N s j|)
    · simpa [safeArg] using hc
    · simp [safeArg]; unfold depth; positivity
  have he : π*kappa (13/15)*spanP N ≤ ((order N:ℝ)+1)*angle N := by
    rw [hm,← hw,kappa]
    linarith only [show 0 ≤ π*spanP N by positivity]
  obtain ⟨ha1,ha2⟩ := omitted hA (2^spanP N) (spanP N) (13/15) (by positivity) le_rfl (by norm_num) he
  rw [hm,Nat.cast_pow,Nat.cast_ofNat] at ha1 ha2
  have hr : ((2:ℝ)^spanP N)^(-alpha (13/15)) ≤ ((2:ℝ)^(decayBits N))⁻¹ := by
    rw [rpow_neg (by positivity)]
    apply inv_anti₀ (by positivity)
    have hl : 25*decayBits N ≤ 106*spanP N := by unfold decayBits; omega
    have hc : 25*(decayBits N:ℝ) ≤ 106*spanP N := by exact_mod_cast hl
    rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),← rpow_natCast (2:ℝ) (decayBits N)]
    apply rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    linarith only [hc,mul_le_mul_of_nonneg_left alphaFloor (Nat.cast_nonneg (α:=ℝ) (spanP N))]
  rw [scaleD,dVal,dDot,safePointExp,max_le_iff,div_le_iff₀ (by positivity),
    div_le_iff₀ (by positivity),damping,div_eq_mul_inv]
  constructor
  · exact ha1.trans ((mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq (by ring))
  · refine ha2.trans ?_
    rw [show 4*exp 7*((2:ℝ)^(decayBits N))⁻¹*(Nat.sqrt N:ℝ)^2 =
      2*(2*exp 7*(Nat.sqrt N:ℝ)^2)*((2:ℝ)^(decayBits N))⁻¹ by ring]
    exact mul_le_mul (le_mul_of_one_le_left (by positivity) (by norm_num)) hr
      (by positivity) (by positivity)

theorem inactiveSmall (hN : 2 ≤ N) (ha : ¬ active N s j) (w : Bool) :
    ‖query N w (safePoint N s) j‖ ≤ allowance N :=
  (guardCorrect hN s j w).trans (guardSmall hN (inactiveScale hN ha))

def pruned (N : ℕ) (w : Bool) (s : ℕ) :=
  ∑ j ∈ (indices (Nat.sqrt N)).filter (active N s),
    treeQuery (balanced N) N w (safePoint N s) j
def prunedData (N s : ℕ) := pack (pruned N false s) (pruned N true s)

theorem omittedLayer (hN : 2 ≤ N) (s : ℕ) (w : Bool) :
    ‖pruned N w s - safeValues N w s‖ ≤ stepSize (places N)/2 := by
  have hp := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have he : 0 ≤ allowance N := by unfold allowance stepSize; positivity
  simp only [pruned,treeQueryEq,safeValues,sum_filter,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ indices (Nat.sqrt N), allowance N := by
      apply sum_le_sum
      intro j _
      by_cases h : active N s j
      · simpa only [ite_eq_left h,sub_self,norm_zero] using he
      rw [ite_eq_right h,zero_sub,norm_neg]
      exact inactiveSmall hN h w
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,indices,Nat.card_Ico]
      have h : ((2*Nat.sqrt N-1:ℕ):ℝ) ≤ 2*Nat.sqrt N := by
        exact_mod_cast Nat.sub_le (2*Nat.sqrt N) 1
      refine (mul_le_mul_of_nonneg_right h he).trans_eq ?_
      unfold allowance
      field_simp
      ring

theorem prunedLoss (hN : 2 ≤ N) : loss N (prunedData N) ≤ 1/16 := by
  have hm : 0 < grid N := by have := (gridBounds N hN).1; omega
  have hr : 0 < boosted N := (radiusUnit _ _ hm).1
  have hd (s : ℕ) : ‖prunedData N s - safeData N s‖ ≤ stepSize (places N) := by
    rw [prunedData,safeData,pack,pack,add_sub_add_comm,← sub_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,mul_one]
    exact (add_le_add (omittedLayer hN s false) (omittedLayer hN s true)).trans_eq (by ring)
  refine le_trans ?_ (placesError N)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [meanNorm,div_le_iff₀ (by positivity),mul_comm]
  exact (sum_le_sum (s := range (grid N)) (fun s _ => hd s)).trans_eq (by simp)

theorem prunedCounts (hN : 2 ≤ N) (hn : n ≤ N) :
    countFrom N (finalValue N (prunedData N)) n = ((rectangles n).card : ℤ) :=
  stableCounts hN _ (lt_of_le_of_lt (prunedLoss hN) (by norm_num)) hn

def count (N n : ℕ) :=
  if 2 ≤ N then countFrom N (finalValue N (prunedData N)) n else 0

theorem countCorrect (hn : n ≤ N) :
    count N n = ((rectangles n).card : ℤ) := by
  unfold count
  split
  · exact prunedCounts (by assumption) hn
  · have hh : n < 2 := by omega
    rw [← formulaCounts hn,formula,show n-1 = 0 by omega,direct,baseline]
    interval_cases n <;> norm_num


theorem sparseFrom (hN : 2^24 ≤ N) : 32*spanP N ≤ Nat.sqrt N := by
  have largeP (p : ℕ) (hp : 25 ≤ p) : (32*(24+2*p))^2 + 2 ≤ 2^p.pred := by
    induction p, hp using Nat.le_induction with
    | base => norm_num
    | succ p hp ih =>
      have he : 2^p.succ.pred = 2^p.pred*2 := by
        rw [← pow_succ,Nat.pred_succ]
        exact congrArg (fun t : ℕ => 2^t) (Nat.succ_pred_eq_of_pos (by omega : 0 < p)).symm
      rw [he]
      nlinarith
  have hp : 25 ≤ precision N := by
    by_contra! h
    have hu := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show precision N ≤ 24 by omega)
    have hl : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide : 1 < 2) _
    omega
  have hh : 2^(precision N).pred < N+2 :=
    Nat.pow_pred_clog_lt_self 2 (by omega)
  have he := largeP _ hp
  rw [sq] at he
  have hk : 4096 ≤ Nat.sqrt N := by
    by_contra! h
    rw [Nat.sqrt_lt] at h
    omega
  unfold spanP
  suffices 32*(24+2*precision N) ≤ Nat.sqrt N by omega
  by_contra! h
  rw [Nat.sqrt_lt] at h
  omega

theorem sparsePairCount (hN : 2^24 ≤ N) :
    requested N ≤ 40*N*spanP N := by
  have hp := sparseFrom hN
  have hm := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hs : (widthNum N : ℝ) ≤ 32*spanP N := by
    rw [widthNum,ite_eq_left hp,min_eq_right (by omega)]
    push_cast
    exact le_rfl
  have hspan : 1 ≤ spanP N := by unfold spanP; omega
  have hwide {s j : ℕ} (h : active N s j) :
      |turns N s j - (tag N j s:ℝ)| ≤ (spanP N:ℝ)/Nat.sqrt N := by
    unfold active angle centered at h
    rw [abs_mul,abs_of_pos pi_pos] at h
    apply le_of_mul_le_mul_left _ pi_pos
    refine h.trans ?_
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ π * Nat.sqrt N by positivity)]
  have tags {j : ℕ} (hj : 0 < j) (q : ℤ) :
      (((samplesAt N j).filter (fun s => tag N j s = q)).card:ℝ) ≤
        2*((spanP N:ℝ)/Nat.sqrt N)*grid N/j + 1 := by
    have hm : 0 < grid N := by have := (gridBounds N (by omega)).1; omega
    apply spanCard _ (by positivity)
    intro a ha b hb
    obtain ⟨ga,ea⟩ := mem_filter.mp ha
    obtain ⟨gb,eb⟩ := mem_filter.mp hb
    have xa := abs_le.mp (hwide (mem_filter.mp ga).2)
    have xb := abs_le.mp (hwide (mem_filter.mp gb).2)
    rw [ea] at xa
    rw [eb] at xb
    have hx : turns N a j - turns N b j ≤ 2*((spanP N:ℝ)/Nat.sqrt N) := by
      linarith only [xa.2,xb.1]
    rw [turns,turns,← sub_div,← sub_mul,div_le_iff₀ (by positivity)] at hx
    exact (le_div_iff₀ (by positivity)).mpr hx
  
  have layers {j : ℕ} (hj : 0 < j) :
      ((samplesAt N j).card:ℝ) ≤ 4*((spanP N:ℝ)/Nat.sqrt N)*grid N + 2*j := by
    have ht (s : ℕ) (h : s ∈ samplesAt N j) := tagRange hj h
    have he := sum_fiberwise_of_maps_to ht (fun _ => (1:ℝ))
    simp only [sum_const,nsmul_eq_mul,mul_one] at he
    rw [← he]
    refine (sum_le_sum (fun q _ => tags hj q)).trans ?_
    rw [sum_const,nsmul_eq_mul,Int.card_Icc,sub_zero]
    have h1 : (((j:ℤ)+1).toNat:ℝ) ≤ 2*j := by
      exact_mod_cast (show ((j:ℤ)+1).toNat ≤ 2*j by omega)
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    have h2 : (j:ℝ) ≠ 0 := by positivity
    rw [mul_add,mul_assoc (2:ℝ) (j:ℝ),mul_div_cancel₀ _ h2]
    ring
  
  have hgrid := (gridBounds N (by omega)).2.1
  have hr : (requested N:ℝ) ≤ 40*N*spanP N := by
    rw [requestedSum,Nat.cast_sum]
    let k : ℝ := Nat.sqrt N
    have hk : 0 < k := by unfold k; positivity
    have h1 : k*k ≤ N := by unfold k; exact_mod_cast Nat.sqrt_le N
    have h2 : (grid N:ℝ) ≤ 4*N := by exact_mod_cast hgrid
    have h3 : (1:ℝ) ≤ spanP N := by exact_mod_cast hspan
    have hc : ((indices (Nat.sqrt N)).card:ℝ) ≤ 2*k := by
      rw [indices,Nat.card_Ico]
      unfold k
      exact_mod_cast (Nat.sub_le (2*Nat.sqrt N) 1)
    calc
      _ ≤ ∑ _j ∈ indices (Nat.sqrt N), (4*((spanP N:ℝ)/k)*grid N + 4*k) := by
        apply sum_le_sum
        intro j hj
        obtain ⟨hl,hu⟩ := mem_Ico.mp hj
        have hj' : (j:ℝ) ≤ 2*k := by unfold k; exact_mod_cast hu.le
        exact (layers hl).trans (add_le_add le_rfl (by linarith))
      _ ≤ 2*k*(4*((spanP N:ℝ)/k)*grid N + 4*k) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 8*spanP N*grid N + 8*k*k := by field_simp; ring
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (spanP N)),
          h1,mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) N)]
  exact_mod_cast hr


#print axioms countCorrect
#print axioms sparsePairCount
end Rectangles.Analysis.Safe
