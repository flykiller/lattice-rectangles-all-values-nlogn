import Grouped
noncomputable section
namespace Rectangles.Analysis.Poles
open Finset Counts Real
open scoped Classical

variable {K d : ℕ}

theorem unitsBound (hd : 0 < d) : (units d).card ≤ d := by
  refine le_trans (b := (range d).card) ?_ (card_range d).le
  exact card_le_card_of_injOn val (fun u _ => mem_range.mpr (valBound hd u)) (valInj hd).injOn

theorem unitMass (d : ℕ) : (∑ e ∈ divisors d, (units e).card) = d-1 := by
  have he := sumReduced (d := d) (fun _ => 1)
  simp only [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one] at he
  exact_mod_cast he.symm

theorem rootMass (K : ℕ) :
    (frequencies K).card = ∑ d ∈ Ico 1 (4*K), (units d).card := by
  have he := primitiveIndex (K := K) (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  exact_mod_cast he

theorem rootBound (K : ℕ) : (frequencies K).card ≤ 16*K^2 := by
  rw [rootMass]
  calc
    _ ≤ ∑ _d ∈ Ico 1 (4*K), 4*K := by
      apply sum_le_sum
      intro d hd
      exact (unitsBound (mem_Ico.mp hd).1).trans (mem_Ico.mp hd).2.le
    _ ≤ _ := by
      rw [sum_const,Nat.card_Ico,smul_eq_mul]
      exact (Nat.mul_le_mul_right _ (Nat.sub_le (4*K) 1)).trans_eq (by ring)

def scanKey (d : ℕ) (p : Pair) : Bool × Pair :=
  if d ∣ p.1 then (false,p.1/d,p.2) else (true,(p.1+p.2)/d,p.2)
def scanInverse (d : ℕ) (x : Bool × Pair) : Pair :=
  if x.1 then (x.2.1*d-x.2.2,x.2.2) else (x.2.1*d,x.2.2)
def scanSpace (K d : ℕ) := (univ : Finset Bool) ×ˢ (Icc 1 (4*K/d) ×ˢ Icc 1 (2*K))

theorem scanKeyFacts (hd : 0 < d) (p : Pair) (hp : p ∈ scanPairs K d) :
    scanKey d p ∈ scanSpace K d ∧ scanInverse d (scanKey d p) = p := by
  simp only [scanPairs,directions,mem_filter,List.mem_toFinset,memPairs] at hp
  have ht (x : ℕ) (hx : 0 < x) (hu : x ≤ 4*K) (he : d ∣ x) :
      1 ≤ x/d ∧ x/d ≤ 4*K/d :=
    ⟨Nat.div_pos (Nat.le_of_dvd hx he) hd,Nat.div_le_div_right hu⟩
  by_cases h : d ∣ p.1
  · simp only [scanKey,ite_eq_left h,scanSpace,mem_product,mem_univ,mem_Icc,scanInverse,
      Bool.false_eq_true,ite_false,Nat.div_mul_cancel h,Prod.mk.eta]
    exact ⟨⟨trivial,ht _ (by omega) (by omega) h,by omega⟩,trivial⟩
  · have e := hp.2.resolve_left h
    simp only [scanKey,ite_eq_right h,scanSpace,mem_product,mem_univ,mem_Icc,scanInverse,
      ite_true,Nat.div_mul_cancel e,Nat.add_sub_cancel,Prod.mk.eta]
    exact ⟨⟨trivial,ht _ (by omega) (by omega) e,by omega⟩,trivial⟩

theorem scanBound (K : ℕ) (hd : 0 < d) : (scanPairs K d).card ≤ 4*K*(4*K/d) := by
  have hc : (scanPairs K d).card ≤ (scanSpace K d).card := by
    refine card_le_card_of_injOn (scanKey d) (fun x hx => (scanKeyFacts hd x hx).1) ?_
    intro x hx y hy he
    exact (scanKeyFacts hd x hx).2.symm.trans
      ((congrArg (scanInverse d) he).trans (scanKeyFacts hd y hy).2)
  apply hc.trans_eq
  simp only [scanSpace,card_product,card_univ,Fintype.card_bool,Nat.card_Icc,Nat.add_sub_cancel]
  ring

abbrev DivEntry := (_x : ℕ) × ℕ
def divPairs (m : ℕ) : Finset DivEntry := (Icc 1 m).sigma fun x => x.divisors
def divSpace (m : ℕ) : Finset DivEntry := (Icc 1 m).sigma fun d => Icc 1 (m/d)
def encodeDiv (x : DivEntry) : DivEntry := ⟨x.2,x.1/x.2⟩
def decodeDiv (x : DivEntry) : DivEntry := ⟨x.1*x.2,x.1⟩

theorem divFacts {m : ℕ} (x : DivEntry) (h : x ∈ divPairs m) :
    encodeDiv x ∈ divSpace m ∧ decodeDiv (encodeDiv x) = x := by
  rcases x with ⟨n,d⟩
  simp only [divPairs,mem_sigma,mem_Icc] at h
  have hd := Nat.pos_of_mem_divisors h.2
  have he := (Nat.mem_divisors.mp h.2).1
  have hl := Nat.le_of_dvd h.1.1 he
  simp only [encodeDiv,divSpace,mem_sigma,mem_Icc,decodeDiv,Nat.mul_div_cancel' he]
  exact ⟨⟨⟨hd,hl.trans h.1.2⟩,Nat.div_pos hl hd,Nat.div_le_div_right h.1.2⟩,trivial⟩

theorem sumDivisors (m : ℕ) :
    (∑ d ∈ Icc 1 m, d.divisors.card) ≤ ∑ d ∈ Icc 1 m, m/d := by
  have he : (divPairs m).card ≤ (divSpace m).card := by
    refine card_le_card_of_injOn encodeDiv (fun x hx => (divFacts x hx).1) ?_
    intro x hx y hy h
    exact (divFacts x hx).2.symm.trans ((congrArg decodeDiv h).trans (divFacts y hy).2)
  simpa only [divPairs,divSpace,card_sigma,Nat.card_Icc,Nat.add_sub_cancel] using he

theorem floorSum (m : ℕ) : ((∑ d ∈ Icc 1 m, m/d : ℕ) : ℝ) ≤ m * H m := by
  rw [Nat.cast_sum,H,mul_sum]
  apply sum_le_sum
  intro d _
  rw [← div_eq_mul_inv]
  exact Nat.cast_div_le

def scans (K : ℕ) := ∑ d ∈ Ico 1 (4*K), (scanPairs K d).card
def distribution (K : ℕ) := ∑ d ∈ Ico 1 (4*K), (units d).card * (divisors d).card

theorem totalIndexBound (K : ℕ) :
    scans K + distribution K ≤ 2*(4*K)*(∑ d ∈ Icc 1 (4*K), 4*K/d) := by
  let m := 4*K
  have hs : Ico 1 m ⊆ Icc 1 m := Ico_subset_Icc_self
  have h1 : scans K ≤ m*(∑ d ∈ Icc 1 m, m/d) := by
    rw [scans,mul_sum]
    exact (sum_le_sum (fun d hd => scanBound K (mem_Ico.mp hd).1)).trans
      (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _))
  have h2 : distribution K ≤ m*(∑ d ∈ Icc 1 m, m/d) := by
    refine le_trans ?_ (Nat.mul_le_mul_left m (sumDivisors m))
    rw [distribution,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _))
    apply sum_le_sum
    intro d hd
    exact Nat.mul_le_mul ((unitsBound (mem_Ico.mp hd).1).trans (mem_Ico.mp hd).2.le)
      (card_le_card (filter_subset _ _))
  exact (Nat.add_le_add h1 h2).trans_eq (by unfold m; ring)

/-- The scan and distribution counts for one coefficient array.
    This counts indexed contributions, excluding the convolutions themselves. -/
theorem scanLog {K : ℕ} (hK : 0 < K) :
    ((scans K + distribution K : ℕ) : ℝ) ≤ 64*(K:ℝ)^2*log (8*K) := by
  refine (Nat.cast_le.mpr (totalIndexBound K)).trans ?_
  rw [Nat.cast_mul]
  have h1 := (floorSum (4*K)).trans
    (mul_le_mul_of_nonneg_left (harmonicBound (by omega : 0 < 4*K)) (by positivity))
  refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (2*(4*K)))).trans_eq ?_
  push_cast
  rw [show (2:ℝ)*(4*K) = 8*K by ring]
  ring

theorem scanPrefix {N : ℕ} (hn : 2 ≤ N) :
    ((scans (Nat.sqrt N) + distribution (Nat.sqrt N) : ℕ) : ℝ) ≤
      256*N*log N := by
  have hp := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hl : (Nat.sqrt N:ℝ)^2 ≤ N := by
    rw [sq]; exact_mod_cast Nat.sqrt_le N
  have h1 : (2:ℝ) ≤ N := by exact_mod_cast hn
  have h2 : (Nat.sqrt N:ℝ) ≤ N := by exact_mod_cast Nat.sqrt_le_self N
  have h3 : 8*(Nat.sqrt N:ℝ) ≤ (N:ℝ)^4 := by
    have hg := pow_le_pow_left₀ (by norm_num) h1 3
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg N),h2]
  have he := log_le_log (by positivity) h3
  rw [log_pow] at he
  refine (scanLog hp).trans ?_
  have h4 : 0 ≤ log (8*Nat.sqrt N) := log_nonneg (by
    have : (1:ℝ) ≤ Nat.sqrt N := by exact_mod_cast hp
    linarith)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 64))
    he h4 (by positivity)).trans_eq ?_
  norm_num
  ring

#print axioms rootBound
#print axioms unitMass
#print axioms scanPrefix
end Rectangles.Analysis.Poles
