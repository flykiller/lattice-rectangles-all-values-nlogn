import SharedReflect
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Finset
open scoped Classical
variable {a b c i N sample : ℕ} {S : Finset ℕ} {t : ℝ}

def mirrors (S : Finset ℕ) (t : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y ≤ z →
    x+z-y ∈ S ∧ tag t (x+z-y) = tag t x + tag t z - tag t y

theorem descendRow (h : Extremes S a b c) (hm : mirrors S t) (hi : i ∈ S) :
    ∃ k : ℕ, i = a+(b-a)*k ∧ tag t i = tag t a + (tag t b-tag t a)*k := by
  have hab := h.lt
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hz : a = i
    · exact ⟨0,by simp [hz],by simp [hz]⟩
    have hl := (h.bounds i hi).1
    have hb := h.second i hi (by omega)
    obtain ⟨hj,ht⟩ := hm a h.lo b h.next i hi hab hb
    obtain ⟨k,hk,hk'⟩ := ih (a+i-b) (by omega) hj
    refine ⟨k+1,?_,?_⟩
    · rw [Nat.mul_succ]; omega
    · rw [Nat.cast_add,Nat.cast_one]
      linear_combination hk' - ht

theorem mirrorsSupport (h : Extremes S a b c) (hm : mirrors S t) :
    support (extract t a b c) = S ∧
    index (extract t a b c) (extract t a b c).last = c ∧
    (extract t a b c).base + (extract t a b c).delta * (extract t a b c).last = tag t c := by
  have hab := h.lt
  obtain ⟨k,hk,ht⟩ := descendRow h hm h.hi
  have he : (extract t a b c).last = k := by
    change (c-a)/(b-a) = k
    rw [show c-a = (b-a)*k by omega,Nat.mul_div_cancel_left _ (by omega : 0 < b-a)]
  refine ⟨?_,by rw [he]; exact hk.symm,by rw [he]; exact ht.symm⟩
  rw [support,he]
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hh := Nat.le_of_lt_succ (mem_range.mp hj)
    clear hj hi
    change a+(b-a)*j ∈ S
    induction j with
    | zero => simpa using h.lo
    | succ j ih =>
      have hy := ih (by omega)
      have hu := Nat.mul_le_mul_left (b-a) hh
      rw [Nat.mul_succ] at hu ⊢
      have hh' : a+c-(a+(b-a)*j) ∈ S := by
        by_cases h0 : a = a+(b-a)*j
        · rw [← h0,Nat.add_sub_cancel_left]; exact h.hi
        exact (hm a h.lo _ hy c h.hi (by omega) (by omega)).1
      by_cases hz : b = a+c-(a+(b-a)*j)
      · rw [show a+((b-a)*j+(b-a)) = c by omega]; exact h.hi
      have hm' := (hm b h.next _ hh' c h.hi (by omega) (by omega)).1
      rwa [show b+c-(a+c-(a+(b-a)*j)) = a+((b-a)*j+(b-a)) by omega] at hm'
  · intro hi
    obtain ⟨j,hj,_⟩ := descendRow h hm hi
    have hc := (h.bounds i hi).2
    have hle : j ≤ k := Nat.le_of_mul_le_mul_left (by omega : (b-a)*j ≤ (b-a)*k) (by omega)
    exact mem_image.mpr ⟨j,mem_range.mpr (by omega),hj.symm⟩

theorem mirrorsError (hN : 2 ≤ N) (hm : mirrors S (angle N sample))
    (hbound : ∀ i ∈ S, 0 < i ∧ i ≤ N.sqrt ∧
      ‖phaseAt N sample i (tag (angle N sample) i)‖ ≤ 1/(16*growthR N)) (w p : Bool) :
    ‖stripValue N sample w p S - ∑ i ∈ S, targetRow N sample w p i‖ ≤
      S.card*(tolerance N sample/N.sqrt) := by
  by_cases hh : 1 < S.card
  · obtain ⟨a,b,c,h⟩ := extremesExist S hh
    obtain ⟨hs,hi,ht⟩ := mirrorsSupport h hm
    have hg : good N sample (extract (angle N sample) a b c) := by
      refine ⟨(hbound a h.lo).1,Nat.sub_pos_of_lt h.lt,?_,(hbound a h.lo).2.2,?_⟩
      · rw [hi]; exact (hbound c h.hi).2.1
      · rw [affine,hi,ht]
        exact (hbound c h.hi).2.2
    have he := rowBound hN w p hg
    rw [hs] at he
    rw [stripValue,detectAny h]
    rw [← arrayRowEq hN hg w p] at he
    exact he
  · have hs : S.card ≤ 1 := by omega
    have he : stripValue N sample w p S = ∑ i ∈ S, targetRow N sample w p i := by
      rw [stripValue,smallRow _ _ hs]
      dsimp only
      split
      · rename_i hn
        exact (sum_eq_single_of_mem (S.min' hn) (min'_mem S hn)
          (fun i hi hne => (hne (card_le_one.mp hs _ hi _ (min'_mem S hn))).elim)).symm
      · rename_i hn
        simp [not_nonempty_iff_eq_empty.mp hn]
    rw [he,sub_self,norm_zero]
    have := tolPos N sample
    positivity
end Rectangles.Analysis.Line
