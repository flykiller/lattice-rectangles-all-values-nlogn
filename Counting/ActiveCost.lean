import Active
noncomputable section
namespace Rectangles.Analysis
open Finset Real

def reach (N : ℕ) := 16*spanP N
def samplesAt (N j : ℕ) := (range (grid N)).filter (fun s => active N s j)
def tag (N j s : ℕ) := round (turns N s j)
def requested (N : ℕ) :=
  ∑ s ∈ range (grid N), ((indices (Nat.sqrt N)).filter (active N s)).card

variable {N s j : ℕ}

theorem arcWidth (hn : 2 ≤ N) (hs : active N s j) :
    |turns N s j - (tag N j s:ℝ)| ≤ (reach N:ℝ)/Nat.sqrt N := by
  have hp := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have h2 : widthNum N ≤ 32*reach N := by
    unfold widthNum reach
    split <;> omega
  have h3 : (widthNum N:ℝ) ≤ 32*reach N := by exact_mod_cast h2
  unfold active angle centered at hs
  rw [abs_mul,abs_of_pos pi_pos] at hs
  apply le_of_mul_le_mul_left _ pi_pos
  refine hs.trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ π * Nat.sqrt N by positivity)]

theorem tagRange {N j s : ℕ} (hj : 0 < j) (hs : s ∈ samplesAt N j) :
    tag N j s ∈ Icc (0:ℤ) j := by
  have hl := mem_range.mp (mem_filter.mp hs).1
  have hm : 0 < grid N := by omega
  have h1 : 0 ≤ turns N s j := by unfold turns; positivity
  have h2 : turns N s j < j := by
    rw [turns,div_lt_iff₀ (by positivity),mul_comm (j:ℝ)]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hl) (by positivity)
  have ht := abs_le.mp (abs_sub_round (turns N s j))
  have p : (-1:ℝ) < tag N j s := by unfold tag; linarith
  have q : (tag N j s:ℝ) < j+1 := by unfold tag; linarith
  have p' : (-1:ℤ) < tag N j s := by exact_mod_cast p
  have q' : tag N j s < (j:ℤ)+1 := by exact_mod_cast q
  rw [mem_Icc]; omega

theorem spanCard (S : Finset ℕ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ a ∈ S, ∀ b ∈ S, (a:ℝ) - b ≤ B) :
    (S.card:ℝ) ≤ B+1 := by
  by_cases hn : S.Nonempty
  · have hs : S ⊆ Icc (S.min' hn) (S.max' hn) :=
      fun x hx => mem_Icc.mpr ⟨S.min'_le x hx,S.le_max' x hx⟩
    have hc := card_le_card hs
    rw [Nat.card_Icc] at hc
    have hm := S.min'_le _ (S.max'_mem hn)
    refine (Nat.cast_le.mpr hc).trans ?_
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
    linarith only [h _ (S.max'_mem hn) _ (S.min'_mem hn)]
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]; positivity

theorem tagCount (hn : 2 ≤ N) (hj : 0 < j) (q : ℤ) :
    (((samplesAt N j).filter (fun s => tag N j s = q)).card:ℝ) ≤
      2*((reach N:ℝ)/Nat.sqrt N)*grid N/j + 1 := by
  have hm : 0 < grid N := by have := (gridBounds N hn).1; omega
  apply spanCard _ (by positivity)
  intro a ha b hb
  obtain ⟨ga,ea⟩ := mem_filter.mp ha
  obtain ⟨gb,eb⟩ := mem_filter.mp hb
  have xa := abs_le.mp (arcWidth hn (mem_filter.mp ga).2)
  have xb := abs_le.mp (arcWidth hn (mem_filter.mp gb).2)
  rw [ea] at xa
  rw [eb] at xb
  have hx : turns N a j - turns N b j ≤ 2*((reach N:ℝ)/Nat.sqrt N) := by
    linarith only [xa.2,xb.1]
  rw [turns,turns,← sub_div,← sub_mul,div_le_iff₀ (by positivity)] at hx
  exact (le_div_iff₀ (by positivity)).mpr hx

theorem layerCount (hn : 2 ≤ N) (hj : 0 < j) :
    ((samplesAt N j).card:ℝ) ≤ 4*((reach N:ℝ)/Nat.sqrt N)*grid N + 2*j := by
  have ht (s : ℕ) (h : s ∈ samplesAt N j) := tagRange hj h
  have he := sum_fiberwise_of_maps_to ht (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [← he]
  refine (sum_le_sum (fun q _ => tagCount hn hj q)).trans ?_
  rw [sum_const,nsmul_eq_mul,Int.card_Icc,sub_zero]
  have h1 : (((j:ℤ)+1).toNat:ℝ) ≤ 2*j := by
    exact_mod_cast (show ((j:ℤ)+1).toNat ≤ 2*j by omega)
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
  have h2 : (j:ℝ) ≠ 0 := by positivity
  rw [mul_add,mul_assoc (2:ℝ) (j:ℝ),mul_div_cancel₀ _ h2]
  ring

theorem requestedSum (N : ℕ) :
    requested N = ∑ j ∈ indices (Nat.sqrt N), (samplesAt N j).card := by
  simp only [requested,samplesAt]
  have he (S : Finset ℕ) : S.card = ∑ _s ∈ S, (1:ℕ) := by simp
  simp only [he,sum_filter]
  rw [sum_comm]

theorem activePairCount (hn : 2 ≤ N) : requested N ≤ 40*N*reach N := by
  have hp := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hm := (gridBounds N hn).2.1
  have hq : 1 ≤ reach N := by unfold reach spanP; omega
  have hr : (requested N:ℝ) ≤ 40*N*reach N := by
    rw [requestedSum,Nat.cast_sum]
    let k : ℝ := Nat.sqrt N
    have hk : 0 < k := by unfold k; positivity
    have h1 : k*k ≤ N := by unfold k; exact_mod_cast Nat.sqrt_le N
    have h2 : (grid N:ℝ) ≤ 4*N := by exact_mod_cast hm
    have h3 : (1:ℝ) ≤ reach N := by exact_mod_cast hq
    have hc : ((indices (Nat.sqrt N)).card:ℝ) ≤ 2*k := by
      rw [indices,Nat.card_Ico]
      unfold k
      exact_mod_cast (Nat.sub_le (2*Nat.sqrt N) 1)
    calc
      _ ≤ ∑ _j ∈ indices (Nat.sqrt N), (4*((reach N:ℝ)/k)*grid N + 4*k) := by
        apply sum_le_sum
        intro j hj
        obtain ⟨hl,hu⟩ := mem_Ico.mp hj
        have hj' : (j:ℝ) ≤ 2*k := by unfold k; exact_mod_cast hu.le
        exact (layerCount hn hl).trans (add_le_add le_rfl (by linarith))
      _ ≤ 2*k*(4*((reach N:ℝ)/k)*grid N + 4*k) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 8*reach N*grid N + 8*k*k := by field_simp; ring
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (reach N)),
          h1,mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) N)]
  exact_mod_cast hr

#print axioms activePairCount
end Rectangles.Analysis
