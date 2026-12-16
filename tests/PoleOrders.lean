import EndToEnd
import Omission
import ThirdOrder

/- Absolute coefficient sums at all three orders of the poles.
   The first two bounds specialise the estimates used for spreading.
   For the third, group (a,b) by (g,h) = (gcd(a,a+b),a/g).
   At most h distinct values of b/g occur, each with mass at most
   g/a^2. The remaining double harmonic sum is bounded by H(2K)^2. -/
noncomputable section
namespace Rectangles.Analysis.Spread.PoleOrders
open Finset Real Poles Counts
open scoped Classical
variable {N K : ℕ} {p q : Pair}

theorem thirdPair (hN : 0 < N) (w : Bool) (hp : p ∈ directions N.sqrt) :
    (∑ r ∈ frequencies N.sqrt,
      ‖scalar (weights N) N.sqrt w p * p3 w p.1 (p.1+p.2) r‖)
      ≤ (poleGcd p : ℝ) * (1/(p.1 : ℝ)^2) := by
  obtain ⟨ha,hj,hs,_⟩ := included hp
  have he : (frequencies N.sqrt).filter (fun r => r^p.1 = 1 ∧ r^(p.1+p.2) = 1) =
      roots (poleGcd p) := by
    rw [poleGcd,← commonRoots ha hj]
    ext r
    rw [mem_filter,mem_inter,← rootMem ha,← rootMem hj]
    exact ⟨And.right,fun h => ⟨hs h.1,h⟩⟩
  let c : ℂ := if w then 1/((p.1:ℂ)^2*↑(p.1+p.2)) else 0
  let z := scalar (weights N) N.sqrt w p
  have eq (r : ℂ) : ‖z * p3 w p.1 (p.1+p.2) r‖ =
      if r^p.1 = 1 ∧ r^(p.1+p.2) = 1 then ‖z*c‖ else 0 := by
    unfold c p3
    split <;> simp
  change (∑ r ∈ frequencies N.sqrt, ‖z * p3 w p.1 (p.1+p.2) r‖) ≤ _
  simp_rw [eq]
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,rootCard (show 0 < poleGcd p from Nat.gcd_pos_of_pos_left _ ha)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hz : ‖z‖ ≤ (p.1:ℝ) := scalarBound hN w p ha
  have ha' : 0 < (p.1 : ℝ) := by exact_mod_cast ha
  have hj' : 0 < ((p.1+p.2 : ℕ) : ℝ) := by exact_mod_cast hj
  have hv : (p.1:ℝ) ≤ ((p.1+p.2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right p.1 p.2
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right hz (norm_nonneg c)).trans ?_
  unfold c
  split
  · rw [norm_div,norm_one,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
    field_simp
    exact hv
  · rw [norm_zero,mul_zero]
    positivity

def key (p : Pair) : Pair := (poleGcd p, p.1/poleGcd p)
def keys (K : ℕ) := Icc 1 (2*K) ×ˢ Icc 1 (2*K)

theorem keyMem (hp : p ∈ directions K) : key p ∈ keys K := by
  simp only [directions,List.mem_toFinset,memPairs] at hp
  have ha : 0 < p.1 := by omega
  have h : 0 < poleGcd p := Nat.gcd_pos_of_pos_left _ ha
  have hl : poleGcd p ≤ p.1 := Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)
  have hq := Nat.div_pos hl h
  have hu := Nat.div_le_self p.1 (poleGcd p)
  simp only [key,keys,mem_product,mem_Icc]
  omega

theorem fiber (hp : key p = q) : p.1 = q.2*q.1 ∧ q.1 ∣ p.2 := by
  subst q
  refine ⟨(Nat.div_mul_cancel (Nat.gcd_dvd_left p.1 (p.1+p.2))).symm,?_⟩
  have h := Nat.dvd_sub (Nat.gcd_dvd_right p.1 (p.1+p.2)) (Nat.gcd_dvd_left p.1 (p.1+p.2))
  simpa [key,poleGcd] using h

theorem countFiber (K : ℕ) (hq : q ∈ keys K) :
    ((directions K).filter (fun p => key p = q)).card ≤ q.2 := by
  have hg : 0 < q.1 := (mem_Icc.mp (mem_product.mp hq).1).1
  rw [← card_range q.2]
  apply card_le_card_of_injOn (fun p : Pair => p.2/q.1)
  · intro p hp
    obtain ⟨h,hk⟩ := mem_filter.mp hp
    simp only [directions,List.mem_toFinset,memPairs] at h
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hg).mpr (h.2.1.trans_eq (fiber hk).1))
  · intro p hp r hr he
    obtain ⟨h1,h2⟩ := fiber (mem_filter.mp hp).2
    obtain ⟨h3,h4⟩ := fiber (mem_filter.mp hr).2
    refine Prod.ext (h1.trans h3.symm) ?_
    have hm := congrArg (fun x : ℕ => x*q.1) he
    change p.2/q.1*q.1 = r.2/q.1*q.1 at hm
    rwa [Nat.div_mul_cancel h2,Nat.div_mul_cancel h4] at hm

theorem pairSum (K : ℕ) :
    (∑ p ∈ directions K, (poleGcd p : ℝ) * (1/(p.1:ℝ)^2)) ≤ (H (2*K))^2 := by
  have maps : ∀ p ∈ directions K, key p ∈ keys K := fun _ h => keyMem h
  rw [← sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ q ∈ keys K, (q.1:ℝ)⁻¹*(q.2:ℝ)⁻¹ := by
      apply sum_le_sum
      intro q hq
      let S := (directions K).filter (fun p => key p = q)
      let x : ℝ := q.1 * (1/((q.2:ℝ)*q.1)^2)
      refine le_trans (b := ∑ _p ∈ S, x) ?_ ?_
      · apply le_of_eq
        apply sum_congr rfl
        intro p hp
        have h := (mem_filter.mp hp).2
        have hg : poleGcd p = q.1 := congrArg Prod.fst h
        rw [hg, (fiber h).1, Nat.cast_mul]
      · rw [sum_const,nsmul_eq_mul]
        have hc : (S.card:ℝ) ≤ q.2 := by exact_mod_cast countFiber K hq
        have hx : 0 ≤ x := by unfold x; positivity
        refine (mul_le_mul_of_nonneg_right hc hx).trans_eq ?_
        have h1 : 0 < q.1 := (mem_Icc.mp (mem_product.mp hq).1).1
        have h2 : 0 < q.2 := (mem_Icc.mp (mem_product.mp hq).2).1
        unfold x
        field_simp
    _ = _ := by
      rw [keys, sum_product, H, sq]
      simp only [← mul_sum, ← sum_mul]

theorem thirdMass (hN : 0 < N) (w : Bool) :
    (∑ r ∈ frequencies N.sqrt, ‖collect p3 N.sqrt (weights N) w r‖)
      ≤ (H (2*N.sqrt))^2 := by
  unfold collect
  refine (sum_le_sum (fun r _ => norm_sum_le _ _)).trans ?_
  rw [sum_comm]
  exact (sum_le_sum (fun _ hp => thirdPair hN w hp)).trans (pairSum _)

theorem threeOrders (hN : 2 ≤ N) (w : Bool) :
    let massOf := fun P : Column =>
      ∑ r ∈ frequencies N.sqrt, ‖collect P N.sqrt (weights N) w r‖
    massOf p1 ≤ 768*(N:ℝ)^2 ∧
    massOf p2 ≤ 160*N*precision N ∧
    massOf p3 ≤ 100*(precision N:ℝ)^2 := by
  have hn : 0 < N := by omega
  have hlog := (logEnvelope hN).trans (mul_le_mul_of_nonneg_left (logN hn) (by norm_num))
  have hk : (N.sqrt:ℝ)^2 ≤ N := by rw [sq]; exact_mod_cast Nat.sqrt_le N
  refine ⟨(columnMass hn false w).trans ?_,(columnMass hn true w).trans ?_,
    (thirdMass hn w).trans ?_⟩
  · simp only [oneSide,Bool.false_eq_true,ite_false]
    linarith only [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) N)]
  · simp only [oneSide,ite_true]
    linarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) N)]
  · have hh : H (2*N.sqrt) ≤ 10*precision N := by
      have hm := harmonicMono (show 2*N.sqrt ≤ 4*N.sqrt by omega)
      unfold envelope at hlog
      linarith only [hm,hlog]
    exact (pow_le_pow_left₀ (harmonicPos _) hh 2).trans_eq (by ring)

#print axioms threeOrders
open Lean in
run_cmd do
  for a in ← Lean.collectAxioms ``threeOrders do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom {a}"
  logInfo "Three pole orders verified"
end Rectangles.Analysis.Spread.PoleOrders
end
