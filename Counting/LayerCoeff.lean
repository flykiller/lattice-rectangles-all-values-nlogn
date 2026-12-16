import Rational
noncomputable section
namespace Rectangles.Analysis.Poles
open Finset Counts

def level (w : Bool) (a j n : ℕ) :=
  ∑ k ∈ Icc 1 (n-1), if a ∣ k ∧ j ∣ n-k then
    (if w then (k:ℂ)/a else 1) else 0
def factor (w : Bool) (p : Pair) : ℂ := if w then ((p.1-p.2:ℕ):ℂ) else 1
def layerEntry (w : Bool) (p : Pair) (n : ℕ) :=
  factor w p * level w p.1 (p.1+p.2) n

theorem degree {p q : Pair} (h : q.2 ≤ q.1) :
    p.1 * (q.1-q.2) + (p.1+p.2)*q.2 = m p q := by
  rw [Nat.add_mul,← add_assoc,← Nat.mul_add,Nat.sub_add_cancel h,m]

theorem layerIndex {p : Pair} {n : ℕ} (ha : 0 < p.1) (w : Bool) :
    (∑ q ∈ (pairs n).toFinset, (kernel w n p q : ℂ)) = layerEntry w p n := by
  let Q := (pairs n).toFinset.filter (fun q => m p q = n)
  let T := (Icc 1 (n-1)).filter (fun k => p.1 ∣ k ∧ (p.1+p.2) ∣ n-k)
  have he (q : Pair) : (kernel w n p q : ℂ) =
      if m p q = n then (if w then (gap p q:ℂ) else 1) else 0 := by
    cases w <;> simp [kernel]
  simp_rw [he]
  rw [← sum_filter,layerEntry,level,← sum_filter,mul_sum]
  let F (q : Pair) := p.1*(q.1-q.2)
  let G (k : ℕ) : Pair := (k/p.1+(n-k)/(p.1+p.2),(n-k)/(p.1+p.2))
  have hj : 0 < p.1+p.2 := by omega
  have hf (q : Pair) (hq : q ∈ Q) :
      F q ∈ T ∧ G (F q) = q := by
    simp only [Q,mem_filter,List.mem_toFinset,memPairs] at hq
    have d := (degree (p := p) hq.1.2.1.le).trans hq.2
    have hx := Nat.mul_pos ha (Nat.sub_pos_of_lt hq.1.2.1)
    have hy := Nat.mul_pos hj hq.1.1
    have e : n-F q = (p.1+p.2)*q.2 := by unfold F; omega
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hx,by unfold F; omega⟩,
      Nat.dvd_mul_right _ _,by rw [e]; exact Nat.dvd_mul_right _ _⟩,?_⟩
    simp only [G,e,F,Nat.mul_div_cancel_left _ ha,Nat.mul_div_cancel_left _ hj,
      Nat.sub_add_cancel hq.1.2.1.le,Prod.mk.eta]
  have hg (k : ℕ) (hk : k ∈ T) : G k ∈ Q ∧ F (G k) = k := by
    simp only [T,mem_filter,mem_Icc] at hk
    have hy : 0 < n-k := by omega
    have hu := Nat.div_pos (Nat.le_of_dvd hk.1.1 hk.2.1) ha
    have hv := Nat.div_pos (Nat.le_of_dvd hy hk.2.2) hj
    have hl := Nat.div_le_self k p.1
    have hl' := Nat.div_le_self (n-k) (p.1+p.2)
    have he : F (G k) = k := by simp [F,G,Nat.mul_div_cancel' hk.2.1]
    refine ⟨mem_filter.mpr ⟨?_,?_⟩,he⟩
    · simp only [G,List.mem_toFinset,memPairs]; omega
    · rw [← degree (by simp [G])]
      change F (G k) + (p.1+p.2)*((n-k)/(p.1+p.2)) = n
      rw [he,Nat.mul_div_cancel' hk.2.2]; omega
  refine sum_bij' (fun q _ => F q) (fun k _ => G k)
    (fun q hq => (hf q hq).1) (fun k hk => (hg k hk).1)
    (fun q hq => (hf q hq).2) (fun k hk => (hg k hk).2) ?_
  intro q _
  have hn : (p.1:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  cases w <;> simp [factor,gap,F,mul_div_cancel_left₀ _ hn]

theorem firstCut (K h : ℕ) (w : Bool) (n : ℕ) :
    (exactS (cutoff K h) w n : ℂ) =
      ∑ p ∈ (pairs (K+h)).toFinset, layerEntry w p n := by
  have he (p : Pair) :
      ∑ q ∈ (pairs n).toFinset, mainPart (cutoff K h) (kernel w n) p q =
        if p.1 ≤ K+h then ∑ q ∈ (pairs n).toFinset, kernel w n p q else 0 := by
    by_cases hp : p.1 ≤ K+h <;> simp [hp,mainPart,cutoff]
  rw [exactS,bothSum,sum_product]
  simp_rw [he]
  rw [← sum_filter]
  have hsub : ((pairs n).toFinset.filter (fun p => p.1 ≤ K+h)) ⊆ (pairs (K+h)).toFinset := by
    intro p hp
    simp only [mem_filter,List.mem_toFinset,memPairs] at hp ⊢
    exact ⟨hp.1.1,hp.1.2.1,hp.2⟩
  rw [sum_subset hsub]
  · rw [Int.cast_sum]
    apply sum_congr rfl
    intro p hp
    simp only [List.mem_toFinset,memPairs] at hp
    rw [Int.cast_sum]
    exact layerIndex (by omega) w
  · intro p hp hn
    simp only [mem_filter,List.mem_toFinset,memPairs] at hp hn
    apply sum_eq_zero
    intro q hq
    simp only [List.mem_toFinset,memPairs] at hq
    have := Nat.le_mul_of_pos_right p.1 (by omega : 0 < q.1)
    exact ite_eq_right (by unfold m; omega)

theorem rationalEntries (K : ℕ) (μ : ℕ → ℝ) (w : Bool) (n : ℕ) :
    rationalCoeff K μ w n =
      ∑ p ∈ (pairs (2*K-1)).toFinset, (phi K μ p.1 : ℂ)*layerEntry w p n := by
  have he (h : ℕ) (hh : h ∈ range K) :
      (μ h : ℂ) * ∑ p ∈ (pairs (K+h)).toFinset, layerEntry w p n =
      ∑ p ∈ (pairs (2*K-1)).toFinset,
        ((if p.1 ≤ K+h then μ h else 0 : ℝ) : ℂ)*layerEntry w p n := by
    have hs : (pairs (K+h)).toFinset =
        (pairs (2*K-1)).toFinset.filter (fun p => p.1 ≤ K+h) := by
      ext p
      simp only [List.mem_toFinset,mem_filter,memPairs]
      rw [mem_range] at hh
      omega
    rw [hs,sum_filter,mul_sum]
    apply sum_congr rfl
    intro p _
    split <;> simp
  simp only [rationalCoeff,firstCut]
  rw [sum_congr rfl he,sum_comm]
  simp only [phi,Complex.ofReal_sum,sum_mul]

#print axioms rationalEntries
end Rectangles.Analysis.Poles
