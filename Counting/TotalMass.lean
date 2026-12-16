import PoleMass
noncomputable section
namespace Rectangles.Analysis.Spread
open Finset Real Poles Counts
open scoped Classical

variable {N K a j : ℕ}

def envelope (K : ℕ) := 1 + 2*H (4*K)
def oneSide (K : ℕ) (ord : Bool) : ℝ :=
  if ord then envelope K else 6*(4*(K:ℝ))^2

theorem envelopeOne (K : ℕ) : 1 ≤ envelope K :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (harmonicPos _))

theorem sideBound (ord : Bool) (ha : 0 < a) (hj : 0 < j) (hk : a ≤ 4*K)
    (hs : roots a ⊆ frequencies K) :
    (∑ r ∈ frequencies K, side ord a j r) ≤ oneSide K ord := by
  have he : (frequencies K).filter (fun r => r^a = 1) = roots a := by
    ext r
    rw [mem_filter,← rootMem ha]
    exact ⟨And.right,fun hr => ⟨hs hr,hr⟩⟩
  simp only [side,← sum_filter,he]
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  have hl : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h1 : (a:ℝ) ≤ 4*K := by exact_mod_cast hk
  have h2 := harmonicMono hk
  have ht := harmonicPos a
  have h3 : a + 2*a*H a ≤ (a:ℝ)*envelope K := by
    unfold envelope
    linarith only [mul_le_mul_of_nonneg_left h2 hp.le]
  cases ord
  · simp only [major,Bool.false_eq_true,ite_false,← mul_sum,sum_add_distrib,sum_const,
      nsmul_eq_mul,mul_one,rootCard ha,oneSide]
    have hh := pow_le_pow_left₀ hp.le h1 2
    have hs : (a:ℝ) ≤ (a:ℝ)^2 := by nlinarith
    linarith only [geomViaMoment ha hj,poweredMoment ha hj,hh,hs,sq_nonneg (a:ℝ)]
  · simp only [major,ite_true,← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,
      rootCard ha,oneSide]
    rw [div_le_iff₀ hp]
    linarith only [h3,poweredGeom ha hj]

theorem perPair (hN : 0 < N) (ord w : Bool) {p : Pair} (hp : p ∈ directions (Nat.sqrt N)) :
    (∑ r ∈ frequencies (Nat.sqrt N),
      ‖scalar (weights N) (Nat.sqrt N) w p * column ord w p.1 (p.1+p.2) r‖)
      ≤ 2*oneSide (Nat.sqrt N) ord := by
  obtain ⟨ha,hj,hs,ht⟩ := included hp
  simp only [directions,List.mem_toFinset,memPairs] at hp
  have hm (r : ℂ) (_ : r ∈ frequencies (Nat.sqrt N)) :
      ‖scalar (weights N) (Nat.sqrt N) w p * column ord w p.1 (p.1+p.2) r‖ ≤
        side ord p.1 (p.1+p.2) r + side ord (p.1+p.2) p.1 r := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (scalarBound hN w p ha) (norm_nonneg _)).trans
      (pairPoint ord w ha (by omega) (by omega) r)
  refine (sum_le_sum hm).trans ?_
  rw [sum_add_distrib,two_mul]
  exact add_le_add (sideBound ord ha hj (by omega) hs) (sideBound ord hj ha (by omega) ht)

theorem directionCount (N : ℕ) : (directions (Nat.sqrt N)).card ≤ 4*N := by
  have he : directions (Nat.sqrt N) ⊆ range (2*Nat.sqrt N) ×ˢ range (2*Nat.sqrt N) := by
    intro p hp
    simp only [directions,List.mem_toFinset,memPairs] at hp
    rw [mem_product,mem_range,mem_range]
    omega
  refine (card_le_card he).trans ?_
  rw [card_product,card_range,show 2*Nat.sqrt N*(2*Nat.sqrt N) = 4*(Nat.sqrt N*Nat.sqrt N) by ring]
  exact Nat.mul_le_mul_left _ (Nat.sqrt_le N)

theorem columnMass (hN : 0 < N) (ord w : Bool) :
    (∑ r ∈ frequencies (Nat.sqrt N), ‖collect (column ord) (Nat.sqrt N) (weights N) w r‖)
      ≤ 8*N*oneSide (Nat.sqrt N) ord := by
  unfold collect
  refine (sum_le_sum (fun r _ => norm_sum_le _ _)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (fun _ hp => perPair hN ord w hp)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have ht : 0 ≤ oneSide (Nat.sqrt N) ord := by
    have := envelopeOne (Nat.sqrt N)
    unfold oneSide
    split <;> nlinarith [sq_nonneg (4*(Nat.sqrt N:ℝ))]
  have hc : ((directions (Nat.sqrt N)).card:ℝ) ≤ 4*N := by exact_mod_cast directionCount N
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

theorem packedMass (hN : 0 < N) (ord : Bool) :
    mass N ord ≤ 16*N*oneSide (Nat.sqrt N) ord := by
  let K := Nat.sqrt N
  let f := fun (w : Bool) (r : ℂ) => collect (column ord) K (weights N) w r
  have he : mass N ord = ∑ r ∈ frequencies K, ‖pack (f false r) (f true r)‖ := by
    have hr := congrArg Complex.re (primitiveIndex (K := K)
      (fun r => (‖pack (f false r) (f true r)‖ : ℂ)))
    simp only [Complex.re_sum,Complex.ofReal_re] at hr
    rw [hr,mass,sources,sum_sigma]
    apply sum_congr rfl
    intro d hd
    apply sum_congr rfl
    intro u _
    unfold coefficient f
    rw [jointWeightEq,convolutionValueEq ord _ _ _ (mem_Ico.mp hd).1,
      convolutionValueEq ord _ _ _ (mem_Ico.mp hd).1]
  rw [he]
  have hb (r : ℂ) (_ : r ∈ frequencies K) :
      ‖pack (f false r) (f true r)‖ ≤ ‖f false r‖ + ‖f true r‖ := by
    unfold pack
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul,Complex.norm_I,mul_one])
  refine (sum_le_sum hb).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add (columnMass hN ord false) (columnMass hN ord true)).trans_eq (by ring)

#print axioms packedMass
end Rectangles.Analysis.Spread
