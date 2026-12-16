import Special

namespace Rectangles.Geometry
open Finset Counts

theorem squareCost (n : ℕ) (v : Pair) : cost n (squareSpec v) = boxCost n (v.1+v.2) := by
  have he : m (red v) (gcdP v,gcdP v) = v.1+v.2 := by
    have h1 : gcdP v * (red v).1 = v.1 := congrArg Prod.fst (restore v)
    have h2 : gcdP v * (red v).2 = v.2 := congrArg Prod.snd (restore v)
    simp only [m]
    rw [mul_comm _ (gcdP v),mul_comm _ (gcdP v),h1,h2]
  simp only [cost,squareSpec,Prod.swap,he,boxCost,room,sq]

theorem squareSum {n N : ℕ} (hn : n ≤ N) :
    (∑ s ∈ squares N, cost n s) =
      ∑ k ∈ Icc 1 (n-1), (((k-1)/2 : ℕ) : ℤ)*boxCost n k := by
  have hi : Function.Injective squareSpec := by
    intro x y he
    have hf := congrArg (fun s : Spec => dil s.2.1 s.1) he
    simpa only [squareSpec,restore] using hf
  let S := (pairs N).toFinset.filter (fun v => v.1+v.2 < n)
  have he : (∑ q ∈ S, boxCost n (q.1+q.2)) =
      ∑ q ∈ (pairs N).toFinset, boxCost n (q.1+q.2) := by
    apply sum_subset (filter_subset _ _)
    intro q hq h
    have hx : n ≤ q.1+q.2 := le_of_not_gt (fun e => h (mem_filter.mpr ⟨hq,e⟩))
    simp [boxCost,roomZero hx]
  have hs (v : Pair) (h : v ∈ S) : v.1+v.2 ∈ Icc 1 (n-1) := by
    simp only [S,mem_filter,List.mem_toFinset,memPairs,mem_Icc] at h ⊢
    omega
  rw [squares,sum_image hi.injOn]
  simp_rw [squareCost]
  rw [← he,← sum_fiberwise_of_maps_to hs]
  apply sum_congr rfl
  intro k hk
  rw [mem_Icc] at hk
  have hc : (∑ _b ∈ Icc 1 ((k-1)/2), boxCost n k) = (((k-1)/2 : ℕ) : ℤ)*boxCost n k := by
    rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  rw [← hc]
  refine sum_bij' (fun q _ => q.2) (fun b _ => (k-b,b)) ?_ ?_ ?_ (fun _ _ => rfl) ?_
  · intro q hq
    simp only [mem_filter,S,List.mem_toFinset,memPairs,mem_Icc] at hq ⊢
    omega
  · intro b hb
    simp only [mem_filter,S,List.mem_toFinset,memPairs,mem_Icc] at hb ⊢
    omega
  · intro q hq
    exact Prod.ext (by dsimp; have := (mem_filter.mp hq).2; omega) rfl
  · intro q hq
    rw [(mem_filter.mp hq).2]

theorem primitiveSum (N k : ℕ) (w : Bool) :
    primitive N w k = ∑ s ∈ strict N, kernel w k s.1 s.2 := by
  simp only [primitive,totalSum _ _ (uniquePairs N),strict,sum_product]
  rw [sum_comm, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases h : gcdP p = 1 <;> simp [prim,h]

theorem strictCost {N : ℕ} {s : Spec} (h : s ∈ strict N) (n : ℕ) :
    cost n s = boxCost n (m s.1 s.2) + room n (m s.1 s.2) * gap s.1 s.2 := by
  obtain ⟨⟨⟨_,ha,_⟩,_⟩,_,hx,_⟩ := memStrict.mp h
  by_cases hc : m s.1 s.2 ≤ n
  · have he := placements _ _ _ _ n ha.le hx.le hc
    unfold cost boxCost room m gap
    simp only [Prod.swap,sq]
    exact_mod_cast he
  · have hz := Nat.sub_eq_zero_of_le (lt_of_not_ge hc).le
    simp [cost,boxCost,room,hz]

theorem strictSum (n N : ℕ) :
    (∑ s ∈ strict N, cost n s) =
      ∑ k ∈ Icc 1 (n-1),
        (boxCost n k * primitive N false k + room n k * primitive N true k) := by
  simp only [primitiveSum,mul_sum,← sum_add_distrib]
  rw [sum_comm (s := Icc 1 (n-1))]
  apply sum_congr rfl
  intro s hs
  have hk : 0 < m s.1 s.2 := by
    obtain ⟨_,hq⟩ := mem_product.mp hs
    exact positiveM N _ _ (List.mem_toFinset.mp (mem_filter.mp (mem_product.mp hs).1).1)
      (List.mem_toFinset.mp hq)
  by_cases h : m s.1 s.2 < n
  · rw [sum_eq_single_of_mem (m s.1 s.2) (mem_Icc.mpr ⟨hk,by omega⟩)]
    · simp [kernel,strictCost hs]
    · intro k _ hne
      simp [kernel,Ne.symm hne]
  · have hz := Nat.sub_eq_zero_of_le (le_of_not_gt h)
    rw [sum_eq_zero]
    · simp [cost,hz]
    · intro k hk'
      rw [mem_Icc] at hk'
      simp [kernel,show m s.1 s.2 ≠ k by omega]

#print axioms squareSum
#print axioms strictSum
end Rectangles.Geometry
