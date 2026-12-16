import Classes

namespace Rectangles.Geometry
open Finset

def room (n k : ℕ) := ((n-k : ℕ) : ℤ)
def boxCost (n k : ℕ) := room n k ^ 2

theorem roomZero {n k : ℕ} (h : n ≤ k) : room n k = 0 := by
  simp [room,Nat.sub_eq_zero_of_le h]

theorem roomCast {n k : ℕ} (h : k ≤ n) : room n k = (n:ℤ)-k := Nat.cast_sub h

theorem axisSum {n N : ℕ} (hn : n ≤ N) :
    (∑ s ∈ axis N, cost n s) = (∑ k ∈ Icc 1 n, room n k)^2 := by
  have he : (∑ k ∈ Icc 1 n, room n k) = ∑ k ∈ Icc 1 N, room n k := by
    apply sum_subset (Icc_subset_Icc le_rfl hn)
    intro k hk he
    simp only [mem_Icc] at hk he
    exact roomZero (by omega)
  rw [he,sq]
  simp only [axis,positivePairs,sum_product,sum_singleton,cost,m,Prod.swap,
    one_mul,zero_mul,add_zero,room,← mul_sum,← sum_mul]

theorem diagonalSum {n N : ℕ} (hn : n ≤ N) :
    (∑ s ∈ diagonal N, cost n s) =
      ∑ k ∈ Icc 1 n, ((k-1 : ℕ) : ℤ)*boxCost n k := by
  let S := (positivePairs N).filter (fun q => q.1+q.2 ≤ N)
  have he : (∑ s ∈ diagonal N, cost n s) = ∑ q ∈ S, boxCost n (q.1+q.2) := by
    simp only [diagonal,sum_product,sum_singleton,S,cost,m,Prod.swap,boxCost,room,sq,one_mul]
    apply sum_congr rfl
    intro q _
    rw [add_comm q.2]
  have hs (q : Pair) (h : q ∈ S) : q.1+q.2 ∈ Icc 1 N := by
    simp only [S,positivePairs,mem_filter,mem_product,mem_Icc] at h ⊢
    omega
  rw [he,← sum_fiberwise_of_maps_to hs]
  have hsub : (∑ k ∈ Icc 1 n, ((k-1 : ℕ) : ℤ)*boxCost n k) =
      ∑ k ∈ Icc 1 N, ((k-1 : ℕ) : ℤ)*boxCost n k := by
    apply sum_subset (Icc_subset_Icc le_rfl hn)
    intro k hk e
    simp only [mem_Icc] at hk e
    simp [boxCost,roomZero (show n ≤ k by omega)]
  rw [hsub]
  apply sum_congr rfl
  intro k hk
  rw [mem_Icc] at hk
  have hc : (∑ _b ∈ Icc 1 (k-1), boxCost n k) = ((k-1 : ℕ) : ℤ)*boxCost n k := by
    rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  rw [← hc]
  refine sum_bij' (fun q _ => q.2) (fun b _ => (k-b,b)) ?_ ?_ ?_ (fun _ _ => rfl) ?_
  · intro q hq
    simp only [mem_filter,S,positivePairs,mem_product,mem_Icc] at hq ⊢
    omega
  · intro b hb
    simp only [mem_filter,S,positivePairs,mem_product,mem_Icc] at hb ⊢
    omega
  · intro q hq
    exact Prod.ext (by dsimp; have := (mem_filter.mp hq).2; omega) rfl
  · intro q hq
    rw [(mem_filter.mp hq).2]

theorem linearRooms (n k : ℕ) (h : k ≤ n) :
    2*(∑ i ∈ Icc 1 k, room n i) = (k:ℤ)*(2*n-k-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega),mul_add,ih (by omega),roomCast h]
    push_cast
    ring

theorem diagonalRooms (n k : ℕ) (h : k ≤ n) :
    12*(∑ i ∈ Icc 1 k, ((i-1:ℕ):ℤ)*boxCost n i) =
      (k:ℤ)*(k-1)*(6*(n:ℤ)^2-8*n*(k+1)+(k+1)*(3*k+2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega),mul_add,ih (by omega),boxCost,roomCast h,
      Nat.add_sub_cancel]
    push_cast
    ring

theorem baselineCount {n N : ℕ} (hn : n ≤ N) :
    (∑ s ∈ axis N, cost n s) + (∑ s ∈ diagonal N, cost n s) = baseline n := by
  rw [axisSum hn,diagonalSum hn,baseline]
  have h := linearRooms n n le_rfl
  have d := diagonalRooms n n le_rfl
  have he : 12*((∑ i ∈ Icc 1 n, room n i)^2 +
      ∑ i ∈ Icc 1 n, ((i-1:ℕ):ℤ)*boxCost n i) =
      2*((n:ℤ)*(n-1)*(n-1)*(2*n-1)) := by
    rw [mul_add,d,show ∀ x : ℤ, 12*x^2=3*(2*x)^2 by intro x; ring,h]
    ring
  omega

#print axioms baselineCount
end Rectangles.Geometry
