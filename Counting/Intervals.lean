import Correction
noncomputable section
namespace Rectangles.Analysis
open Finset Window

def leftSet (K j : ℕ) := if j ≤ K then Icc 1 (j-1) else ∅
def rightSet (K j : ℕ) := Icc (max 1 (j-K)) ((j-1)/2)
def indices (K : ℕ) := Ico 1 (2*K)

theorem byFirst (K : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ p ∈ (pairs K).toFinset, f p.1 p.2) =
      ∑ j ∈ indices K, ∑ b ∈ leftSet K j, f j b := by
  have ht (p : Pair) (hp : p ∈ (pairs K).toFinset) : p.1 ∈ indices K := by
    simp only [indices,mem_Ico,List.mem_toFinset,memPairs] at *
    omega
  rw [← sum_fiberwise_of_maps_to ht]
  apply sum_congr rfl
  intro j hj
  rw [indices,mem_Ico] at hj
  refine sum_bij' (fun p _ => p.2) (fun b _ => (j,b)) ?_ ?_ ?_ (fun _ _ => rfl) ?_
  · intro p hp
    simp only [mem_filter,List.mem_toFinset,memPairs] at hp
    simp only [leftSet,ite_eq_left (show j ≤ K by omega),mem_Icc]
    omega
  · intro b hb
    by_cases h : j ≤ K
    · simp only [leftSet,ite_eq_left h,mem_Icc] at hb
      simp only [mem_filter,List.mem_toFinset,memPairs]
      refine ⟨⟨hb.1,?_,h⟩,trivial⟩
      omega
    · simp [leftSet,h] at hb
  · intro p hp
    exact Prod.ext (mem_filter.mp hp).2.symm rfl
  · intro p hp
    rw [(mem_filter.mp hp).2]

theorem bySum (K : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ p ∈ (pairs K).toFinset, f (p.1+p.2) p.2) =
      ∑ j ∈ indices K, ∑ b ∈ rightSet K j, f j b := by
  have ht (p : Pair) (hp : p ∈ (pairs K).toFinset) : p.1+p.2 ∈ indices K := by
    simp only [indices,mem_Ico,List.mem_toFinset,memPairs] at *
    omega
  rw [← sum_fiberwise_of_maps_to ht]
  apply sum_congr rfl
  intro j hj
  rw [indices,mem_Ico] at hj
  refine sum_bij' (fun p _ => p.2) (fun b _ => (j-b,b)) ?_ ?_ ?_ (fun _ _ => rfl) ?_
  · intro p hp
    simp only [mem_filter,List.mem_toFinset,memPairs] at hp
    rw [rightSet,mem_Icc,← intervalJ j _ K hj.1]
    omega
  · intro b hb
    rw [rightSet,mem_Icc,← intervalJ j _ K hj.1] at hb
    simp only [mem_filter,List.mem_toFinset,memPairs]
    omega
  · intro p hp
    exact Prod.ext (by dsimp; have := (mem_filter.mp hp).2; omega) rfl
  · intro p hp
    rw [(mem_filter.mp hp).2]

def sum0 (V : ℂ → ℂ) (z : ℂ) (s : Finset ℕ) := ∑ b ∈ s, V (z^b)
def sum1 (K : ℕ) (V : ℂ → ℂ) (z : ℂ) (s : Finset ℕ) :=
  ∑ b ∈ s, ((b : ℂ)/K) * V (z^b)

def dVal (N : ℕ) (z : ℂ) (j : ℕ) := D (order N) (angle N) (z^j)
def dDot (N : ℕ) (z : ℂ) (j : ℕ) := z^j * deriv (D (order N) (angle N)) (z^j)

def leftTerm (N : ℕ) (w : Bool) (z : ℂ) (j b : ℕ) : ℂ :=
  if w then ((j : ℂ)-b) * (dDot N z j * geom (z^b) - dVal N z j * moment (z^b))
  else dVal N z j * geom (z^b)

def rightTerm (N : ℕ) (w : Bool) (z : ℂ) (j b : ℕ) : ℂ :=
  if w then ((j : ℂ)-2*b) * (dVal N z j * moment (z^b))
  else -(dVal N z j * (1+geom (z^b)))

theorem splitDirection (N : ℕ) (w : Bool) (z : ℂ) (p : Pair)
    (hp : p ∈ (pairs (Nat.sqrt N)).toFinset) :
    contribution N w z p =
      leftTerm N w z p.1 p.2 + rightTerm N w z (p.1+p.2) p.2 := by
  simp only [List.mem_toFinset,memPairs] at hp
  cases w <;> simp only [contribution,leftTerm,rightTerm,dVal,dDot,Nat.cast_add,
    Nat.cast_sub hp.2.1.le,ite_true,Bool.false_eq_true,ite_false] <;> ring

/-- An interval query with the four normalized sums in (7) and (8). -/
def query (N : ℕ) (w : Bool) (z : ℂ) (j : ℕ) : ℂ :=
  let K := Nat.sqrt N
  let L := leftSet K j
  let R := rightSet K j
  if w then dDot N z j * ((j : ℂ)*sum0 geom z L - K*sum1 K geom z L) +
    dVal N z j * ((j : ℂ)*sum0 moment z R - 2*K*sum1 K moment z R -
      j*sum0 moment z L + K*sum1 K moment z L)
  else dVal N z j * (sum0 geom z L - R.card - sum0 geom z R)

theorem unscale {K : ℕ} (hK : 0 < K) (V : ℂ → ℂ) (z : ℂ) (s : Finset ℕ) :
    K * sum1 K V z s = ∑ b ∈ s, (b : ℂ)*V (z^b) := by
  have hc : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [sum1,mul_sum]
  apply sum_congr rfl
  intro b _
  field_simp

theorem queryEq (N : ℕ) (hN : 0 < N) (w : Bool) (z : ℂ) (j : ℕ) :
    query N w z j =
      (∑ b ∈ leftSet (Nat.sqrt N) j, leftTerm N w z j b) +
      (∑ b ∈ rightSet (Nat.sqrt N) j, rightTerm N w z j b) := by
  have hk := Nat.sqrt_pos.mpr hN
  cases w
  · simp only [query,leftTerm,rightTerm,Bool.false_eq_true,ite_false,sum0,
      sum_neg_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
    ring
  · simp only [query,leftTerm,rightTerm,ite_true,sum0,mul_assoc (2 : ℂ) (Nat.sqrt N : ℂ),
      unscale hk,sub_mul,mul_sub,sum_sub_distrib]
    simp only [mul_assoc, mul_left_comm (↑j : ℂ) (dDot N z j),
      mul_left_comm (↑j : ℂ) (dVal N z j),mul_left_comm _ (dVal N z j),
      mul_left_comm _ (dDot N z j),← mul_sum]
    ring

theorem intervalIdentity (N : ℕ) (hN : 0 < N) (w : Bool) (z : ℂ) :
    correction N w z = ∑ j ∈ indices (Nat.sqrt N), query N w z j := by
  unfold correction
  rw [sum_congr rfl (splitDirection N w z),sum_add_distrib,byFirst,bySum,
    ← sum_add_distrib]
  exact sum_congr rfl fun j _ => (queryEq N hN w z j).symm

#print axioms intervalIdentity
end Rectangles.Analysis
